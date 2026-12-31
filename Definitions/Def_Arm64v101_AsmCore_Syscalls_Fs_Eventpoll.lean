/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Eventpoll.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux `eventfd2`, `epoll_create1`, `epoll_ctl`, and `epoll_pwait` Syscalls (`AsmCore.Syscalls.Fs.Eventpoll`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/linux/eventfd.h:7-9` (`EFD_SEMAPHORE`, `EFD_CLOEXEC`, `EFD_NONBLOCK`)
  - `include/linux/eventfd.h:26-27` (`EFD_SHARED_FCNTL_FLAGS`, `EFD_FLAGS_SET`)
  - `fs/eventfd.c:118-174,379-417` (`eventfd_poll`, `do_eventfd`, `SYSCALL_DEFINE2(eventfd2)`)
  - `include/uapi/linux/eventpoll.h:23-86` (`EPOLL_CLOEXEC`, `EPOLL_CTL_*`, `EPOLL*`,
    `struct epoll_event`)
  - `include/linux/eventpoll.h:76-100` (`ep_op_has_event`, `epoll_put_uevent`)
  - `fs/eventpoll.c:216-222,2494-2548,2639-2875` (`EPOLLEXCLUSIVE_OK_BITS`, `EP_MAX_EVENTS`,
    `do_epoll_create`, `SYSCALL_DEFINE1(epoll_create1)`, `do_epoll_ctl_file`, `do_epoll_ctl`,
    `SYSCALL_DEFINE4(epoll_ctl)`, `ep_check_params`, `do_epoll_wait`, `do_epoll_pwait`,
    `SYSCALL_DEFINE6(epoll_pwait)`)
- **Purpose & Key Exports**: Shared `EFD_*` and `EPOLL*` UAPI constants, architecture-parameterized
  `struct epoll_event` memory helpers (`epollEventSize`, `epollEventDataOff`, `readEpollEvent`,
  `writeEpollEvent`, `writeEpollEvents`, `allEpollEventsWritable`), readiness/validity predicates
  (`eventfdReadyEvents`, `epollInterestSupported`, `epollAllLevelEventfd`,
  `epollReadyEventfdEvents`, `ValidEpollEntryEvent`, `ValidEpollBatch`, `ValidEpollDelivery`),
  and ISA-neutral syscall handlers (`execEventfd2`, `execEpollCreate1`, `execEpollCtl`,
  `execEpollPwaitRel`).
-/

@[expose] public section

namespace AsmCore

/-! ## `eventfd2` & `epoll` UAPI Constants -/

/-- Linux `eventfd2(2)` flags (`include/uapi/linux/eventfd.h:7-9`,
    `include/linux/eventfd.h:26-27`). -/
def EFD_SEMAPHORE : BitVec 32 := 0x00000001#32
def EFD_NONBLOCK  : BitVec 32 := O_NONBLOCK_W32
def EFD_CLOEXEC   : BitVec 32 := O_CLOEXEC_W32
def EFD_FLAGS_SET : BitVec 32 := EFD_CLOEXEC ||| EFD_NONBLOCK ||| EFD_SEMAPHORE

/-- Linux `epoll_create1(2)` close-on-exec flag (`include/uapi/linux/eventpoll.h:23`). -/
def EPOLL_CLOEXEC : BitVec 32 := O_CLOEXEC_W32

/-- Linux `epoll_ctl(2)` opcodes (`include/uapi/linux/eventpoll.h:26-28`). -/
def EPOLL_CTL_ADD : BitVec 32 := 1#32
def EPOLL_CTL_DEL : BitVec 32 := 2#32
def EPOLL_CTL_MOD : BitVec 32 := 3#32

/-- Linux `struct epoll_event.events` mask bits (`include/uapi/linux/eventpoll.h:31-69`). -/
def EPOLLIN        : BitVec 32 := 0x00000001#32
def EPOLLPRI       : BitVec 32 := 0x00000002#32
def EPOLLOUT       : BitVec 32 := 0x00000004#32
def EPOLLERR       : BitVec 32 := 0x00000008#32
def EPOLLHUP       : BitVec 32 := 0x00000010#32
def EPOLLNVAL      : BitVec 32 := 0x00000020#32
def EPOLLRDNORM    : BitVec 32 := 0x00000040#32
def EPOLLRDBAND    : BitVec 32 := 0x00000080#32
def EPOLLWRNORM    : BitVec 32 := 0x00000100#32
def EPOLLWRBAND    : BitVec 32 := 0x00000200#32
def EPOLLMSG       : BitVec 32 := 0x00000400#32
def EPOLLRDHUP     : BitVec 32 := 0x00002000#32
def EPOLLEXCLUSIVE : BitVec 32 := 0x10000000#32
def EPOLLWAKEUP    : BitVec 32 := 0x20000000#32
def EPOLLONESHOT   : BitVec 32 := 0x40000000#32
def EPOLLET        : BitVec 32 := 0x80000000#32

/-- Bits permitted alongside `EPOLLEXCLUSIVE` (`fs/eventpoll.c:216-217`). -/
def EPOLLEXCLUSIVE_OK_BITS : BitVec 32 :=
  EPOLLIN ||| EPOLLOUT ||| EPOLLERR ||| EPOLLHUP ||| EPOLLWAKEUP ||| EPOLLET ||| EPOLLEXCLUSIVE

/-! ## `struct epoll_event` Memory Helpers -/

/-- Byte size of Linux `struct epoll_event` (`include/uapi/linux/eventpoll.h:77-86`):
    `12` bytes on packed x86-64 (`.packed12`), `16` bytes on AArch64 and other 64-bit
    architectures (`.natural16`). -/
def epollEventSize (abi : SyscallAbi) : Nat :=
  match abi.epollEventLayout with
  | .natural16 => 16
  | .packed12  => 12

/-- Byte offset of `data` inside `struct epoll_event` (`4` for `.packed12`, `8` for `.natural16`). -/
def epollEventDataOff (abi : SyscallAbi) : BitVec 64 :=
  match abi.epollEventLayout with
  | .natural16 => 8#64
  | .packed12  => 4#64

/-- Copy one `struct epoll_event` from user memory `mem` at `ptr` (`fs/eventpoll.c:2756`
    `copy_from_user`). Returns `.errno EFAULT` on wrap/unreadable memory, `.trap` on lazy-free
    memory, and `.ok ev` otherwise. -/
def readEpollEvent (abi : SyscallAbi) (mem : Memory) (ptr : BitVec 64) : FsResolve EpollEvent :=
  let sz := epollEventSize abi
  if !decide (ptr.toNat + sz ≤ 2 ^ 64) || !mem.allPerm (·.r) ptr sz then
    .errno EFAULT
  else if !mem.canRead ptr sz then
    .trap "epoll_event in lazy-free memory"
  else
    .ok { events := mem.read32 ptr, data := mem.read64 (ptr + epollEventDataOff abi) }

/-- Write one `struct epoll_event` to `mem` at `ptr` (`include/linux/eventpoll.h:93-100`
    `epoll_put_uevent`: writes `events` and `data`, leaving any alignment padding untouched). -/
def writeEpollEvent (abi : SyscallAbi) (mem : Memory) (ptr : BitVec 64) (ev : EpollEvent) : Memory :=
  (mem.write32 ptr ev.events).write64 (ptr + epollEventDataOff abi) ev.data

/-- Write a sequence of `struct epoll_event` entries starting at `eventsPtr`. -/
def writeEpollEvents (abi : SyscallAbi) (mem : Memory) (eventsPtr : BitVec 64) :
    List EpollEvent → Memory
  | [] => mem
  | ev :: rest =>
    writeEpollEvents abi (writeEpollEvent abi mem eventsPtr ev)
      (eventsPtr + BitVec.ofNat 64 (epollEventSize abi)) rest

/-- True when all `n` contiguous `struct epoll_event` slots starting at `eventsPtr` are writable
    in `mem` (`epoll_put_uevent` `scoped_user_write_access_size`). -/
def allEpollEventsWritable (abi : SyscallAbi) (mem : Memory) (eventsPtr : BitVec 64) (n : Nat) : Bool :=
  let sz := epollEventSize abi
  decide (eventsPtr.toNat + n * sz ≤ 2 ^ 64) && mem.canWrite eventsPtr (n * sz)

/-! ## `eventfd2` (`19`), `epoll_create1` (`20`), and `epoll_ctl` (`21`) -/

/-- `eventfd2(count, flags)` (`fs/eventfd.c:379,414` `SYSCALL_DEFINE2(eventfd2)` -> `do_eventfd`):
    - validates `flags & ~EFD_FLAGS_SET == 0` (`-EINVAL` otherwise);
    - allocates the lowest free descriptor via `os.fs.allocFdFrom 0` (`-EMFILE` when full) with
      `O_RDWR`, `cloexec` (`EFD_CLOEXEC`), `nonblock` (`EFD_NONBLOCK`), and
      `.eventfd { count := (a0.truncate 32).zeroExtend 64, semaphore := (flags & EFD_SEMAPHORE) != 0 }`.
    - `[INTENTIONAL_OVERAPPROX]`: Kernel slab/IDA `-ENOMEM` is not modeled (consistent with
      `execOpenat` and `execSocket`). -/
def execEventfd2 (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let initCount := (args.a0.truncate 32).zeroExtend 64
  let flags     := args.a1.truncate 32
  if (flags &&& ~~~EFD_FLAGS_SET) != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    match os.fs.allocFdFrom 0 with
    | none => SyscallResult.retVal mem os (-EMFILE)
    | some fd =>
      let desc : FdEntry :=
        { ino      := 0
          accMode  := .rdwr
          cloexec  := (flags &&& EFD_CLOEXEC) != 0#32
          nonblock := (flags &&& EFD_NONBLOCK) != 0#32
          kind     := .eventfd { count := initCount, semaphore := (flags &&& EFD_SEMAPHORE) != 0#32 } }
      SyscallResult.retVal mem (os.setFs (os.fs.setFd fd (some desc))) fd

/-- `epoll_create1(flags)` (`fs/eventpoll.c:2494,2525` `SYSCALL_DEFINE1(epoll_create1)` ->
    `do_epoll_create`):
    - validates `flags & ~EPOLL_CLOEXEC == 0` (`-EINVAL` otherwise);
    - allocates the lowest free descriptor via `os.fs.allocFdFrom 0` (`-EMFILE` when full) with
      `O_RDWR`, `cloexec` (`EPOLL_CLOEXEC`), and an empty `.epoll { interest := [] }`.
    - `[INTENTIONAL_OVERAPPROX]`: Kernel `-ENOMEM` is not modeled (consistent with `execOpenat`
      and `execSocket`). -/
def execEpollCreate1 (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let flags := args.a0.truncate 32
  if (flags &&& ~~~EPOLL_CLOEXEC) != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    match os.fs.allocFdFrom 0 with
    | none => SyscallResult.retVal mem os (-EMFILE)
    | some fd =>
      let desc : FdEntry :=
        { ino      := 0
          accMode  := .rdwr
          cloexec  := (flags &&& EPOLL_CLOEXEC) != 0#32
          nonblock := false
          kind     := .epoll { interest := [] } }
      SyscallResult.retVal mem (os.setFs (os.fs.setFd fd (some desc))) fd

/-- `epoll_ctl(epfd, op, fd, event)` (`fs/eventpoll.c:2639,2726,2750` `SYSCALL_DEFINE4(epoll_ctl)` ->
    `do_epoll_ctl` -> `do_epoll_ctl_file`):
    - when `op != EPOLL_CTL_DEL` (`ep_op_has_event`), copies `struct epoll_event` from `event`
      (`-EFAULT` on unreadable/wrapping pointer, trapping on lazy-free memory);
    - resolves `epfd` then `fd` via `os.fs.lookupFd` (`-EBADF` if negative/closed or `.oPath`,
      matching `fs/eventpoll.c:2731-2738` `CLASS(fd, ...)` -> `fdget` rejecting `FMODE_PATH`);
    - rejects non-pollable targets (`.localFile`, `.localDir`, `.memfd`) with `-EPERM`
      (`file_can_poll`), self-registration (`epfd == fd`) and non-epoll `epfd` with `-EINVAL`,
      and invalid `EPOLLEXCLUSIVE` uses with `-EINVAL`;
    - masks out `EPOLLWAKEUP` (unprivileged `ep_take_care_of_epollwakeup`) and sets
      `EPOLLERR | EPOLLHUP` on stored `EPOLL_CTL_ADD`/`EPOLL_CTL_MOD` masks (`fs/eventpoll.c:2694,2714`);
    - handles `EPOLL_CTL_ADD` (`-EEXIST` if already present), `EPOLL_CTL_DEL` (`-ENOENT` if absent),
      `EPOLL_CTL_MOD` (`-ENOENT` if absent, `-EINVAL` if existing entry has `EPOLLEXCLUSIVE`), and
      returns `-EINVAL` on unknown opcodes.
    - `[INTENTIONAL_SCOPE]`: Fails closed with `.Exception` on `EPOLLONESHOT` (so `epoll_pwait`
      never mutates `EpollDesc`), nested `.epoll` targets (`epfd ≠ fd`), `.stdio`/`.devUrandom`/`.custom`
      targets, or `.custom` `epfd`. -/
def execEpollCtl (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let rawEpfd := args.a0.truncate 32
  let op      := args.a1.truncate 32
  let rawTfd  := args.a2.truncate 32
  let evPtr   := args.a3
  let evRes : FsResolve EpollEvent :=
    if op != EPOLL_CTL_DEL then readEpollEvent abi mem evPtr else .ok {}
  match evRes with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok ev =>
    match os.fs.lookupFd rawEpfd with
    | .errno err => SyscallResult.retVal mem os (-err)
    | .trap msg  => SyscallResult.trap mem os msg
    | .ok (epFd, epDesc) =>
      match epDesc.kind with
      | .oPath => SyscallResult.retVal mem os (-EBADF)
      | _ =>
        match os.fs.lookupFd rawTfd with
        | .errno err => SyscallResult.retVal mem os (-err)
        | .trap msg  => SyscallResult.trap mem os msg
        | .ok (tFd, tDesc) =>
          match tDesc.kind with
          | .oPath =>
            SyscallResult.retVal mem os (-EBADF)
          | .localFile | .localDir | .memfd =>
            SyscallResult.retVal mem os (-EPERM)
          | .custom _ =>
            SyscallResult.trap mem os "unmodeled custom fd"
          | _ =>
            if epFd == tFd then
              SyscallResult.retVal mem os (-EINVAL)
            else
              match epDesc.kind with
              | .custom _ => SyscallResult.trap mem os "unmodeled custom fd"
              | .epoll ep =>
                match tDesc.kind with
                | .eventfd _ | .socket _ =>
                  let evEvents := ev.events &&& ~~~EPOLLWAKEUP
                  if op != EPOLL_CTL_DEL && (evEvents &&& EPOLLONESHOT) != 0#32 then
                    SyscallResult.trap mem os "unmodeled epoll_ctl EPOLLONESHOT"
                  else if op != EPOLL_CTL_DEL && (evEvents &&& EPOLLEXCLUSIVE) != 0#32 &&
                      (op == EPOLL_CTL_MOD ||
                        (op == EPOLL_CTL_ADD && (evEvents &&& ~~~EPOLLEXCLUSIVE_OK_BITS) != 0#32)) then
                    SyscallResult.retVal mem os (-EINVAL)
                  else if op == EPOLL_CTL_ADD then
                    match ep.find? tFd with
                    | some _ => SyscallResult.retVal mem os (-EEXIST)
                    | none =>
                      let stored : EpollEvent :=
                        { events := evEvents ||| EPOLLERR ||| EPOLLHUP, data := ev.data }
                      let fs' := os.fs.setFd epFd (some { epDesc with kind := .epoll (ep.add tFd stored) })
                      SyscallResult.retVal mem (os.setFs fs') 0#64
                  else if op == EPOLL_CTL_DEL then
                    match ep.find? tFd with
                    | none => SyscallResult.retVal mem os (-ENOENT)
                    | some _ =>
                      let fs' := os.fs.setFd epFd (some { epDesc with kind := .epoll (ep.remove tFd) })
                      SyscallResult.retVal mem (os.setFs fs') 0#64
                  else if op == EPOLL_CTL_MOD then
                    match ep.find? tFd with
                    | none => SyscallResult.retVal mem os (-ENOENT)
                    | some prev =>
                      if (prev.events &&& EPOLLEXCLUSIVE) != 0#32 then
                        SyscallResult.retVal mem os (-EINVAL)
                      else
                        let stored : EpollEvent :=
                          { events := evEvents ||| EPOLLERR ||| EPOLLHUP, data := ev.data }
                        let fs' := os.fs.setFd epFd (some { epDesc with kind := .epoll (ep.modify tFd stored) })
                        SyscallResult.retVal mem (os.setFs fs') 0#64
                  else
                    SyscallResult.retVal mem os (-EINVAL)
                | _ =>
                  SyscallResult.trap mem os "unmodeled epoll_ctl target fd"
              | _ =>
                SyscallResult.retVal mem os (-EINVAL)

/-! ## `epoll_pwait` (`22`) Readiness & Relational Semantics -/

/-- Exact `eventfd_poll` (`fs/eventfd.c:164-173`) readiness bits masked by registered `regMask`:
    - `EPOLLIN` when `count > 0`;
    - `EPOLLERR` when `count == ULLONG_MAX` (`0xffffffffffffffff`);
    - `EPOLLOUT` when `count < ULLONG_MAX - 1` (`0xfffffffffffffffe`). -/
def eventfdReadyEvents (efd : EventfdDesc) (regMask : BitVec 32) : BitVec 32 :=
  let inBit  : BitVec 32 := if efd.count != 0#64 then EPOLLIN else 0#32
  let outBit : BitVec 32 := if decide (efd.count.toNat < 0xfffffffffffffffe) then EPOLLOUT else 0#32
  let errBit : BitVec 32 := if efd.count == 0xffffffffffffffff#64 then EPOLLERR else 0#32
  (inBit ||| outBit ||| errBit) &&& regMask

/-- True when every entry in `ep.interest` targets an open `.eventfd` or pollable `.socket`
    without `EPOLLONESHOT`. -/
def epollInterestSupported (fs : FsState) (ep : EpollDesc) : Bool :=
  ep.interest.all fun (tfd, reg) =>
    (reg.events &&& EPOLLONESHOT) == 0#32 &&
    match fs.fds tfd with
    | some desc =>
      match desc.kind with
      | .eventfd _ => true
      | .socket sock => sock.isPollable
      | _ => false
    | none => false

/-- True when every entry in `ep.interest` is a level-triggered (`EPOLLET` clear) `.eventfd`. -/
def epollAllLevelEventfd (fs : FsState) (ep : EpollDesc) : Bool :=
  ep.interest.all fun (tfd, reg) =>
    (reg.events &&& EPOLLET) == 0#32 &&
    match fs.fds tfd with
    | some { kind := .eventfd _, .. } => true
    | _ => false

/-- Currently ready events across all `.eventfd` entries in `ep.interest` for immediate
    `timeout == 0` polls. -/
def epollReadyEventfdEvents (fs : FsState) (ep : EpollDesc) : List EpollEvent :=
  ep.interest.filterMap fun (tfd, reg) =>
    match fs.fds tfd with
    | some { kind := .eventfd efd, .. } =>
      let rev := eventfdReadyEvents efd reg.events
      if rev != 0#32 then some { events := rev, data := reg.data } else none
    | _ => none

/-- Predicate characterizing a single valid event `ev` delivered for registered `(tfd, reg)`:
    - preserves the exact registered user cookie (`ev.data = reg.data`) and is non-zero (`ev.events ≠ 0`);
    - for `.eventfd efd`, restricts `ev.events` to `reg.events` intersected with `EPOLLIN | EPOLLOUT`
      (plus `EPOLLERR` only if `efd.count == ULLONG_MAX`, unreachable via userspace `write`);
    - for a pollable `.socket sock`, restricts `ev.events` to
      `(reg.events & (EPOLLIN | EPOLLPRI | EPOLLOUT | EPOLLRDNORM | EPOLLRDBAND | EPOLLWRNORM |
      EPOLLWRBAND | EPOLLMSG | EPOLLRDHUP)) | EPOLLERR | EPOLLHUP`. -/
def ValidEpollEntryEvent (fs : FsState) (tfd : BitVec 64) (reg : EpollEvent) (ev : EpollEvent) : Prop :=
  ev.data = reg.data ∧ ev.events ≠ 0#32 ∧
  match fs.fds tfd with
  | some desc =>
    match desc.kind with
    | .eventfd efd =>
      let allowed := reg.events &&&
        (EPOLLIN ||| EPOLLOUT ||| if efd.count == 0xffffffffffffffff#64 then EPOLLERR else 0#32)
      (ev.events &&& ~~~allowed) = 0#32
    | .socket sock =>
      sock.isPollable = true ∧
      (ev.events &&& ~~~((reg.events &&&
        (EPOLLIN ||| EPOLLPRI ||| EPOLLOUT ||| EPOLLRDNORM ||| EPOLLRDBAND |||
         EPOLLWRNORM ||| EPOLLWRBAND ||| EPOLLMSG ||| EPOLLRDHUP)) |||
        EPOLLERR ||| EPOLLHUP)) = 0#32
    | _ => False
  | none => False

/-- Pairwise `ValidEpollEntryEvent` correspondence between selected interest entries and delivered
    output events. -/
def ValidEpollPairs (fs : FsState) : List (BitVec 64 × EpollEvent) → List EpollEvent → Prop
  | [], [] => True
  | (tfd, reg) :: ps, ev :: evs =>
    ValidEpollEntryEvent fs tfd reg ev ∧ ValidEpollPairs fs ps evs
  | _, _ => False

/-- Predicate characterizing a batch `outEvents` delivered by one `epoll_pwait` call:
    each delivered event corresponds to a distinct registered target descriptor in `ep.interest`
    satisfying `ValidEpollEntryEvent`. -/
def ValidEpollBatch (fs : FsState) (ep : EpollDesc) (outEvents : List EpollEvent) : Prop :=
  ∃ chosen : List (BitVec 64 × EpollEvent),
    (chosen.map Prod.fst).Nodup ∧
    (∀ p ∈ chosen, p ∈ ep.interest) ∧
    ValidEpollPairs fs chosen outEvents

/-- Deliver `outEvents` into `eventsPtr` (`ep_deliver_event` -> `epoll_put_uevent`):
    - empty `outEvents` returns `0` without touching user memory;
    - non-empty `outEvents` writes all entries when `[eventsPtr, eventsPtr + n * sz)` is writable,
      returns `-EFAULT` when byte `0` of `eventsPtr` is unwritable, and fails closed on partial
      prefix faults. -/
def ValidEpollDelivery (abi : SyscallAbi) (mem : Memory) (os : LinuxOsState)
    (eventsPtr : BitVec 64) (outEvents : List EpollEvent) (post : SyscallResult → Prop) : Prop :=
  if outEvents.isEmpty then
    post (SyscallResult.retVal mem os 0#64)
  else if allEpollEventsWritable abi mem eventsPtr outEvents.length then
    post (SyscallResult.retVal (writeEpollEvents abi mem eventsPtr outEvents) os
      (BitVec.ofNat 64 outEvents.length))
  else if !mem.canWrite eventsPtr 1 then
    post (SyscallResult.retVal mem os EFAULT_RET)
  else
    post (SyscallResult.trap mem os "unmodeled epoll_pwait partial event buffer fault")

/-- Relational `epoll_pwait(epfd, events, maxevents, timeout, sigmask, sigsetsize)`
    (`fs/eventpoll.c:2762-2875` `SYSCALL_DEFINE6(epoll_pwait)` -> `do_epoll_pwait` ->
    `set_user_sigmask` -> `do_epoll_wait` -> `ep_check_params` -> `ep_poll`):
    - validates `sigmask`/`sigsetsize` (`sigmask ≠ 0 ∧ sigsetsize ≠ 8 -> -EINVAL`, unreadable
      `sigmask -> -EFAULT`, readable non-null `sigmask` fails closed);
    - resolves `epfd` via `os.fs.lookupFd` (`-EBADF` if negative/closed or `.oPath`, matching
      `fs/eventpoll.c:2814-2816` `CLASS(fd, f)` -> `fdget` rejecting `FMODE_PATH`), then validates
      `1 ≤ maxevents ≤ INT_MAX / epollEventSize abi` (`-EINVAL`), `access_ok(events, maxevents * sz)`
      (`-EFAULT`), and `epDesc.kind = .epoll ep` (`-EINVAL` on other non-custom fds);
    - fails closed if any entry in `ep.interest` is outside the modeled `.eventfd`/pollable
      `.socket` domain (`!epollInterestSupported os.fs ep`);
    - **Immediate level-triggered `eventfd` fast path** (`timeout == 0` and `epollAllLevelEventfd`):
      computes exact ready events (`epollReadyEventfdEvents`) and delivers any permutation
      truncated to `maxevents` (deterministic `0` when none are ready, deterministic single event
      when one is ready);
    - **Relational non-blocking path** (`timeout == 0` with sockets or `EPOLLET`,
      `[INTENTIONAL_OVERAPPROX]`): delivers any `ValidEpollBatch` of length `0 ≤ n ≤ maxevents`;
    - **Relational positive-timeout path** (`timeout > 0`, `[INTENTIONAL_OVERAPPROX]`): allows
      `-EINTR` or any `ValidEpollBatch` of length `0 ≤ n ≤ maxevents` (capturing timeout expiry `0`,
      immediate readiness, and concurrent multi-threaded eventfd/socket wakeups during the wait);
    - **Relational infinite-timeout path** (`timeout < 0`, `[INTENTIONAL_OVERAPPROX]`): allows
      `-EINTR` or any non-empty `ValidEpollBatch` of length `1 ≤ n ≤ maxevents` (never returning `0`).
    - `[OVERPINNED_BEHAVIOR]`: Validates `sigmask`/`sigsetsize` -> `epfd` -> `maxevents` ->
      `access_ok(events)` -> `is_file_epoll(epfd)`, matching `fs/eventpoll.c:2766-2859`. -/
def execEpollPwaitRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawEpfd    := args.a0.truncate 32
  let eventsPtr  := args.a1
  let maxevents  := args.a2.truncate 32
  let timeout    := args.a3.truncate 32
  let sigmask    := args.a4
  let sigsetsize := args.a5
  let evSz       := epollEventSize abi
  let epMax      := INT_MAX / evSz
  if sigmask != 0#64 && sigsetsize != 8#64 then
    post (SyscallResult.retVal mem os (-EINVAL))
  else if sigmask != 0#64 then
    if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
      post (SyscallResult.retVal mem os EFAULT_RET)
    else
      post (SyscallResult.trap mem os "unmodeled epoll_pwait (non-null sigmask)")
  else
    match os.fs.lookupFd rawEpfd with
    | .errno err => post (SyscallResult.retVal mem os (-err))
    | .trap msg  => post (SyscallResult.trap mem os msg)
    | .ok (_, epDesc) =>
      match epDesc.kind with
      | .oPath => post (SyscallResult.retVal mem os (-EBADF))
      | _ =>
        if maxevents.slt 1#32 || decide (maxevents.toNat > epMax) then
          post (SyscallResult.retVal mem os (-EINVAL))
        else if !decide (eventsPtr.toNat + maxevents.toNat * evSz ≤ abi.userVaLimit.toNat) then
          post (SyscallResult.retVal mem os EFAULT_RET)
        else
          match epDesc.kind with
          | .custom _ => post (SyscallResult.trap mem os "unmodeled custom fd")
          | .epoll ep =>
            if !epollInterestSupported os.fs ep then
              post (SyscallResult.trap mem os "unmodeled epoll_pwait target fd")
            else if timeout == 0#32 then
              if epollAllLevelEventfd os.fs ep then
                let ready := epollReadyEventfdEvents os.fs ep
                ∃ perm : List EpollEvent,
                  List.Perm perm ready ∧
                  ValidEpollDelivery abi mem os eventsPtr (perm.take maxevents.toNat) post
              else
                ∃ outEvents : List EpollEvent,
                  outEvents.length ≤ maxevents.toNat ∧
                  ValidEpollBatch os.fs ep outEvents ∧
                  ValidEpollDelivery abi mem os eventsPtr outEvents post
            else if !timeout.slt 0#32 then
              post (SyscallResult.retVal mem os (-EINTR)) ∨
              ∃ outEvents : List EpollEvent,
                outEvents.length ≤ maxevents.toNat ∧
                ValidEpollBatch os.fs ep outEvents ∧
                ValidEpollDelivery abi mem os eventsPtr outEvents post
            else
              post (SyscallResult.retVal mem os (-EINTR)) ∨
              ∃ outEvents : List EpollEvent,
                1 ≤ outEvents.length ∧
                outEvents.length ≤ maxevents.toNat ∧
                ValidEpollBatch os.fs ep outEvents ∧
                ValidEpollDelivery abi mem os eventsPtr outEvents post
          | _ =>
            post (SyscallResult.retVal mem os (-EINVAL))

namespace Syscall

/-- ISA-neutral dispatch table for the `Eventpoll` family (`eventfd2`, `epoll_create1`,
    `epoll_ctl`, `epoll_pwait`). -/
def eventpollTable (nrs : EventpollNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.eventfd2,     SyscallHandlerRel.ofFn execEventfd2),
   (nrs.epollCreate1, SyscallHandlerRel.ofFn execEpollCreate1),
   (nrs.epollCtl,     SyscallHandlerRel.ofFn execEpollCtl),
   (nrs.epollPwait,   execEpollPwaitRel)]

end Syscall

end AsmCore
