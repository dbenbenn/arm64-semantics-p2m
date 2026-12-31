/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Select.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux `ppoll` Syscall (`AsmCore.Syscalls.Fs.Select`)

Models the Linux `ppoll` syscall (`fs/select.c:1092`, `include/uapi/asm-generic/poll.h:6-40`)
with a deterministic zero-timeout fast path for standard-descriptor validity probes
(`fd ∈ {0, 1, 2}` with `events = 0`, plus ignored `fd < 0`), a relational sleep path for
`nfds = 0` with a positive timeout (`0` or `-EINTR`), and a relational socket-polling path
for pollable sockets (`SocketDesc.isPollable`). Calls outside these subsets fail closed.
-/

@[expose] public section

namespace AsmCore

/-- Linux `struct pollfd` event/revent flags (`include/uapi/asm-generic/poll.h:6-11`):
    `POLLIN = 0x0001`, `POLLOUT = 0x0004`, `POLLERR = 0x0008`, `POLLHUP = 0x0010`,
    `POLLNVAL = 0x0020`. -/
def POLLIN   : BitVec 16 := 0x0001#16
def POLLOUT  : BitVec 16 := 0x0004#16
def POLLERR  : BitVec 16 := 0x0008#16
def POLLHUP  : BitVec 16 := 0x0010#16
def POLLNVAL : BitVec 16 := 0x0020#16

/-- Evaluate `rem` 8-byte `struct pollfd` entries (`{ int fd; short events; short revents; }`,
    `include/uapi/asm-generic/poll.h:28`) starting at index `idx` from `ufds` for non-blocking
    standard-descriptor validity probes (`fd < 0`, or `fd ∈ {0, 1, 2}` with `events = 0`):
    - if `fd < 0` (`fd.slt 0#32`), `do_pollfd` (`fs/select.c:860`) ignores `events`, clears
      `revents := 0`, and leaves the ready count unchanged;
    - if `fd ∈ {0, 1, 2}` and `fs.fds fd = none`, `revents` receives `POLLNVAL` (`0x0020`) and
      the ready count increments by `1`;
    - if `fd ∈ {0, 1, 2}` is an open `.stdio` or `.localFile` descriptor with `events = 0`,
      `revents` receives `0` and the ready count is unchanged;
    - `[INTENTIONAL_SCOPE]`: any other entry returns `none` so `execPpollRel` falls through to
      the relational socket path or fails closed. -/
def evalPpollEntries (fs : FsState) (m : Memory) (ufds : BitVec 64) :
    Nat → Nat → Nat → Option (Memory × Nat)
  | 0, _, count => some (m, count)
  | rem + 1, idx, count =>
    let entry := ufds + BitVec.ofNat 64 (idx * 8)
    let fd := m.read32 entry
    let events := m.read16 (entry + 4#64)
    if fd.slt 0#32 then
      evalPpollEntries fs (m.write16 (entry + 6#64) 0#16) ufds rem (idx + 1) count
    else if (fd != 0#32 && fd != 1#32 && fd != 2#32) || events != 0#16 then
      none
    else
      match fs.fds (fd.zeroExtend 64) with
      | none =>
        if fs.isStdioClosed fd.toNat then
          evalPpollEntries fs (m.write16 (entry + 6#64) POLLNVAL) ufds rem (idx + 1) (count + 1)
        else
          none
      | some desc =>
        if desc.kind == .stdio || desc.kind == .localFile then
          evalPpollEntries fs (m.write16 (entry + 6#64) 0#16) ufds rem (idx + 1) count
        else
          none

/-- True when every 2-byte `revents` slot (`ufds + i * 8 + 6`, `0 ≤ i < nfds`) is writable in `m`
    (`unsafe_put_user(revents, &ufds[i].revents)` in `fs/select.c:1058`). -/
def allPpollReventsWritable (m : Memory) (ufds : BitVec 64) (nfds : Nat) : Bool :=
  (List.range nfds).all fun i => m.canWrite (ufds + BitVec.ofNat 64 (i * 8 + 6)) 2

/-- True when at least one `revents` byte (`ufds + i * 8 + 6`, `0 ≤ i < nfds`) is writable in `m`
    (used to fail closed when `do_sys_poll` would write a prefix of `revents` before faulting). -/
def anyPpollReventsWritable (m : Memory) (ufds : BitVec 64) (nfds : Nat) : Bool :=
  (List.range nfds).any fun i => m.canWrite (ufds + BitVec.ofNat 64 (i * 8 + 6)) 1

/-- Write `revs[i]` to each 2-byte `ufds[i].revents` field (`ufds + i * 8 + 6`,
    `0 ≤ i < revs.length`) in `mem` (`fs/select.c:1026` `unsafe_put_user`). -/
def writePollRevents (mem : Memory) (ufds : BitVec 64) : List (BitVec 16) → Memory
  | [] => mem
  | rev :: rest => writePollRevents (mem.write16 (ufds + 6#64) rev) (ufds + 8#64) rest

/-- Predicate characterizing valid kernel `revents` values written by `ppoll`
    (`fs/select.c:860` `do_pollfd`) for `revs.length` entries starting at `ufds`:
    - `fd < 0`: `revents = 0`;
    - closed/unmapped `fd` or `O_PATH` descriptor: `revents = POLLNVAL` (`0x0020`);
    - pollable socket (`SocketDesc.isPollable`): `revents` only sets bits within
      `(events & (POLLIN | POLLOUT)) | POLLERR | POLLHUP`. -/
def ValidPollRevents (fs : FsState) (ufds : BitVec 64) (mem : Memory) : List (BitVec 16) → Prop
  | [] => True
  | rev :: rest =>
    let fd := mem.read32 ufds
    let events := mem.read16 (ufds + 4#64)
    (if fd.slt 0#32 then
       rev = 0#16
     else
       match fs.fds (fd.zeroExtend 64) with
       | none =>
         (fd.toNat < 3 → fs.isStdioClosed fd.toNat = true) ∧ rev = POLLNVAL
       | some desc =>
         match desc.kind with
         | .oPath => rev = POLLNVAL
         | .socket sock =>
           sock.isPollable = true ∧
             (rev &&& ~~~((events &&& (POLLIN ||| POLLOUT)) ||| POLLERR ||| POLLHUP)) = 0#16
         | _ => False) ∧
    ValidPollRevents fs (ufds + 8#64) mem rest

/-- Relational `ppoll(ufds, nfds, tsp, sigmask, sigsetsize)` (`SYSCALL_DEFINE5(ppoll)` in
    `fs/select.c:1092`, `do_sys_poll` in `fs/select.c:974`, `do_poll` in `fs/select.c:883`, and
    `set_user_sigmask` in `kernel/signal.c`):
    - `tsp` (`a2`) is read via `readTimespec`:
      - when `tsp ≠ 0`: unreadable 16-byte `struct __kernel_timespec` returns `-EFAULT`
        (`get_timespec64`), lazy-free memory traps, and `tv_sec < 0`, `tv_nsec < 0`, or
        `tv_nsec ≥ NSEC_PER_SEC` returns `-EINVAL`;
      - for zero timeout (`tv_sec == 0 && tv_nsec == 0`) or `tsp == 0`, `*tsp` is never written
        (`fs/select.c:310`);
      - for positive finite timeout (`tsp ≠ 0` and `(tv_sec, tv_nsec) ≠ (0, 0)`), `poll_select_finish`
        (`fs/select.c:295-358`) relationally writes any valid remaining timeout `(remSec, remNsec)`
        with `0 ≤ (remSec, remNsec) ≤ (tv_sec, tv_nsec)` when `tsp` is writable, ignores faults on
        unwritable (read-only) `tsp`, and fails closed on partially writable `tsp`.
    - `sigmask` (`a3`) and `sigsetsize` (`a4`):
      - when `sigmask ≠ 0` and `sigsetsize ≠ 8`, returns `-EINVAL`;
      - when `sigmask ≠ 0` and `sigsetsize == 8`, returns `-EFAULT` if unreadable and fails closed
        with `.Exception "unmodeled ppoll (non-null sigmask)"` otherwise.
    - `ufds` (`a0`) and `nfds` (`a1.truncate 32`):
      - `nfds > FsState.maxOpenFds` (`1024`) returns `-EINVAL`;
      - `nfds == 0`: returns `-EFAULT` if `ufds > abi.userVaLimit`, `0` on zero timeout,
        relationally `0` or `-EINTR` on a positive finite timeout, and fails closed on null
        (infinite) timeout;
      - wrap or unreadable `[ufds, ufds + nfds * 8)` returns `-EFAULT` (lazy-free traps);
      - unwritable `revents` returns `-EFAULT` when no `revents` byte is writable and fails closed
        on partial-prefix faults.
    - **Deterministic fast path**: on zero timeout when `evalPpollEntries` succeeds (every entry
      has `fd < 0` or `(fd ∈ {0, 1, 2} ∧ events == 0)` on closed or open `.stdio`/`.localFile`
      descriptors), writes deterministic `revents` (`0` for `fd < 0` or open, `POLLNVAL` for
      closed) and returns the exact count without `-EINTR` or non-determinism.
    - **Relational socket-polling path** (`[INTENTIONAL_OVERAPPROX]`): when at least one entry
      polls a live `SocketDesc.isPollable` socket and every entry is `fd < 0`, closed/`O_PATH`, or
      a pollable socket with `events` within `POLLIN | POLLOUT | POLLERR | POLLHUP`:
      - allows `-EINTR` (zeroing `revents` via `writePollRevents`, matching `fs/select.c:1018-1028`)
        when timeout is null or positive non-zero (never on zero timeout);
      - allows any `revs` of length `nfds` satisfying `ValidPollRevents` (requiring
        `readyCount > 0` on null/infinite timeout, allowing `readyCount ≥ 0` on zero or positive
        timeout), writing `revs` via `writePollRevents` and returning `readyCount`.
    - `[INTENTIONAL_SCOPE]`: Any other timeout/descriptor/event combination fails closed with
      `.Exception`.
    - `[OVERPINNED_BEHAVIOR]`: Validates `tsp` -> `sigmask`/`sigsetsize` -> `nfds` -> `ufds`
      readability -> `revents` writability, matching `fs/select.c:1099-1113`. -/
def execPpollRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let ufds       := args.a0
  let nfds       := (args.a1.truncate 32).toNat
  let tsp        := args.a2
  let sigmask    := args.a3
  let sigsetsize := args.a4
  let vaLim      := abi.userVaLimit.toNat
  let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
      (m1 : Memory) (ret : BitVec 64) : Prop :=
    if tsp == 0#64 || isZeroTimeout then
      post (SyscallResult.retVal m1 os ret)
    else if !mem.canWrite tsp 16 then
      if !mem.canWrite tsp 1 then
        post (SyscallResult.retVal m1 os ret)
      else
        post (SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault")
    else
      ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        post (SyscallResult.retVal
          (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret)
  let checkPostTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool) : Prop :=
    if sigmask != 0#64 && sigsetsize != 8#64 then
      post (SyscallResult.retVal mem os (-EINVAL))
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
        post (SyscallResult.retVal mem os EFAULT_RET)
      else
        post (SyscallResult.trap mem os "unmodeled ppoll (non-null sigmask)")
    else if nfds > FsState.maxOpenFds then
      finishTsp tvSec tvNsec isZeroTimeout mem (-EINVAL)
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ vaLim) then
        finishTsp tvSec tvNsec isZeroTimeout mem EFAULT_RET
      else if isZeroTimeout then
        post (SyscallResult.retVal mem os 0#64)
      else if tsp == 0#64 then
        post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
      else
        finishTsp tvSec tvNsec false mem 0#64 ∨
        finishTsp tvSec tvNsec false mem (-EINTR)
    else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds (nfds * 8) then
      finishTsp tvSec tvNsec isZeroTimeout mem EFAULT_RET
    else if !mem.canRead ufds (nfds * 8) then
      post (SyscallResult.trap mem os "ppoll ufds in lazy-free memory")
    else
      let runRel : Prop :=
        let allRelOk := (List.range nfds).all fun i =>
          let entry := ufds + BitVec.ofNat 64 (i * 8)
          let fd := mem.read32 entry
          let events := mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else
            match os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || os.fs.isStdioClosed fd.toNat
            | some desc =>
              match desc.kind with
              | .oPath => true
              | .socket sock =>
                sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false
        let hasPollableSock := (List.range nfds).any fun i =>
          let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else
            match os.fs.fds (fd.zeroExtend 64) with
            | some desc =>
              match desc.kind with
              | .socket sock => sock.isPollable
              | _ => false
            | none => false
        if allRelOk && hasPollableSock then
          if !allPpollReventsWritable mem ufds nfds then
            if !anyPpollReventsWritable mem ufds nfds then
              finishTsp tvSec tvNsec isZeroTimeout mem EFAULT_RET
            else
              post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
          else if isZeroTimeout then
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents os.fs ufds mem revs ∧
              post (SyscallResult.retVal (writePollRevents mem ufds revs) os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else if tsp == 0#64 then
            post (SyscallResult.retVal
              (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)) ∨
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents os.fs ufds mem revs ∧
              revs.countP (· != 0#16) > 0 ∧
              post (SyscallResult.retVal (writePollRevents mem ufds revs) os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else
            finishTsp tvSec tvNsec false
              (writePollRevents mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents os.fs ufds mem revs ∧
              finishTsp tvSec tvNsec false (writePollRevents mem ufds revs)
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then
          post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
        else if !isZeroTimeout then
          post (SyscallResult.trap mem os "unmodeled ppoll (non-zero timeout)")
        else
          post (SyscallResult.trap mem os "unmodeled ppoll")
      if isZeroTimeout then
        match evalPpollEntries os.fs mem ufds nfds 0 0 with
        | some (m', count) =>
          if !allPpollReventsWritable mem ufds nfds then
            if !anyPpollReventsWritable mem ufds nfds then
              post (SyscallResult.retVal mem os EFAULT_RET)
            else
              post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
          else
            post (SyscallResult.retVal m' os (BitVec.ofNat 64 count))
        | none => runRel
      else
        runRel
  if tsp == 0#64 then
    checkPostTsp 0#64 0#64 false
  else
    match readTimespec mem tsp with
    | .errno e => post (SyscallResult.retVal mem os (-e))
    | .trap msg => post (SyscallResult.trap mem os msg)
    | .ok (tvSec, tvNsec) =>
      if tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC) then
        post (SyscallResult.retVal mem os (-EINVAL))
      else
        checkPostTsp tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64)

/-- Legacy `poll(ufds, nfds, timeout_ms)` (`fs/select.c:1066`): non-blocking (`timeout == 0`)
    standard-descriptor validity probe matching `execPpollRel`. -/
def execPoll (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let ufds    := args.a0
  let nfds    := (args.a1.truncate 32).toNat
  let timeout := args.a2.truncate 32
  let vaLim   := abi.userVaLimit.toNat
  if timeout != 0#32 then
    SyscallResult.trap mem os "unmodeled poll (non-zero timeout)"
  else if nfds > FsState.maxOpenFds then
    SyscallResult.retVal mem os (-EINVAL)
  else if nfds == 0 then
    if ufds.toNat > vaLim then SyscallResult.retVal mem os EFAULT_RET
    else SyscallResult.retVal mem os 0#64
  else
    let totalBytes := nfds * 8
    if !decide (ufds.toNat + totalBytes ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds totalBytes then
      SyscallResult.retVal mem os EFAULT_RET
    else if !mem.canRead ufds totalBytes then
      SyscallResult.trap mem os "poll ufds in lazy-free memory"
    else
      match evalPpollEntries os.fs mem ufds nfds 0 0 with
      | none => SyscallResult.trap mem os "unmodeled poll"
      | some (mem', count) =>
        if allPpollReventsWritable mem ufds nfds then
          SyscallResult.retVal mem' os (BitVec.ofNat 64 count)
        else if !anyPpollReventsWritable mem ufds nfds then
          SyscallResult.retVal mem os EFAULT_RET
        else
          SyscallResult.trap mem os "poll partial revents write fault"

namespace Syscall

/-- ISA-neutral dispatch table for the `Poll` family (`ppoll`). -/
def pollTable (nrs : PollNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.ppoll, execPpollRel)]

end Syscall

end AsmCore
