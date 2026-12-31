/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Kernel/Sys.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Process Control, Identity, Futex Wake, and Affinity Syscalls (`AsmCore.Syscalls.Kernel.Sys`)

Linux transition functions for `set_tid_address`, `futex` (`FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`),
`sched_getaffinity`, `umask`, `getpid`, and `gettid`, modeled after Linux `kernel/fork.c`,
`kernel/futex/`, `kernel/sched/syscalls.c`, and `kernel/sys.c` in a single-process, single-thread
environment.
-/

@[expose] public section

namespace AsmCore

/-- `futex` command `FUTEX_WAIT` (`0`, `include/uapi/linux/futex.h:11`). -/
def FUTEX_WAIT : BitVec 32 := 0#32

/-- `futex` command `FUTEX_WAKE` (`1`, `include/uapi/linux/futex.h:12`). -/
def FUTEX_WAKE : BitVec 32 := 1#32

/-- `futex` command `FUTEX_REQUEUE` (`3`, `include/uapi/linux/futex.h:14`). -/
def FUTEX_REQUEUE : BitVec 32 := 3#32

/-- `futex` command `FUTEX_CMP_REQUEUE` (`4`, `include/uapi/linux/futex.h:15`). -/
def FUTEX_CMP_REQUEUE : BitVec 32 := 4#32

/-- `futex` command `FUTEX_WAKE_OP` (`5`, `include/uapi/linux/futex.h:16`). -/
def FUTEX_WAKE_OP : BitVec 32 := 5#32

/-- `futex` command `FUTEX_WAIT_BITSET` (`9`, `include/uapi/linux/futex.h:20`). -/
def FUTEX_WAIT_BITSET : BitVec 32 := 9#32

/-- `futex` command `FUTEX_WAKE_BITSET` (`10`, `include/uapi/linux/futex.h:21`). -/
def FUTEX_WAKE_BITSET : BitVec 32 := 10#32

/-- `futex` private-process flag `FUTEX_PRIVATE_FLAG` (`128`, `include/uapi/linux/futex.h:26`). -/
def FUTEX_PRIVATE_FLAG : BitVec 32 := 128#32

/-- `futex` realtime clock flag `FUTEX_CLOCK_REALTIME` (`256`, `include/uapi/linux/futex.h:27`). -/
def FUTEX_CLOCK_REALTIME : BitVec 32 := 256#32

/-- `futex` private wake operation `FUTEX_WAKE_PRIVATE` (`FUTEX_WAKE | FUTEX_PRIVATE_FLAG = 129`, `include/uapi/linux/futex.h:35`). -/
def FUTEX_WAKE_PRIVATE : BitVec 32 := 129#32

/-- `futex` private requeue operation `FUTEX_REQUEUE_PRIVATE`
    (`FUTEX_REQUEUE | FUTEX_PRIVATE_FLAG = 131`, `include/uapi/linux/futex.h:36`). -/
def FUTEX_REQUEUE_PRIVATE : BitVec 32 := 131#32

/-- `futex` private compare-and-requeue operation `FUTEX_CMP_REQUEUE_PRIVATE`
    (`FUTEX_CMP_REQUEUE | FUTEX_PRIVATE_FLAG = 132`, `include/uapi/linux/futex.h:37`). -/
def FUTEX_CMP_REQUEUE_PRIVATE : BitVec 32 := 132#32

/-- `futex` private wake-op operation `FUTEX_WAKE_OP_PRIVATE`
    (`FUTEX_WAKE_OP | FUTEX_PRIVATE_FLAG = 133`, `include/uapi/linux/futex.h:38`). -/
def FUTEX_WAKE_OP_PRIVATE : BitVec 32 := 133#32

/-- `futex` private bitset wait operation `FUTEX_WAIT_BITSET_PRIVATE`
    (`FUTEX_WAIT_BITSET | FUTEX_PRIVATE_FLAG = 137`, `include/uapi/linux/futex.h:43`). -/
def FUTEX_WAIT_BITSET_PRIVATE : BitVec 32 := 137#32

/-- `futex` private bitset wake operation `FUTEX_WAKE_BITSET_PRIVATE`
    (`FUTEX_WAKE_BITSET | FUTEX_PRIVATE_FLAG = 138`, `include/uapi/linux/futex.h:44`). -/
def FUTEX_WAKE_BITSET_PRIVATE : BitVec 32 := 138#32

/-- `futex` wildcard bitset mask `FUTEX_BITSET_MATCH_ANY` (`0xffffffff`,
    `include/uapi/linux/futex.h:214`). -/
def FUTEX_BITSET_MATCH_ANY : BitVec 32 := 0xffffffff#32

/-- `FUTEX_WAKE_OP` atomic operation codes (`include/uapi/linux/futex.h:217-223`). -/
def FUTEX_OP_SET         : BitVec 32 := 0#32
def FUTEX_OP_ADD         : BitVec 32 := 1#32
def FUTEX_OP_OR          : BitVec 32 := 2#32
def FUTEX_OP_ANDN        : BitVec 32 := 3#32
def FUTEX_OP_XOR         : BitVec 32 := 4#32
def FUTEX_OP_OPARG_SHIFT : BitVec 32 := 8#32

/-- `FUTEX_WAKE_OP` comparison codes (`include/uapi/linux/futex.h:225-230`). -/
def FUTEX_OP_CMP_EQ : BitVec 32 := 0#32
def FUTEX_OP_CMP_NE : BitVec 32 := 1#32
def FUTEX_OP_CMP_LT : BitVec 32 := 2#32
def FUTEX_OP_CMP_LE : BitVec 32 := 3#32
def FUTEX_OP_CMP_GT : BitVec 32 := 4#32
def FUTEX_OP_CMP_GE : BitVec 32 := 5#32

/-- Validate a futex key address (`kernel/futex/core.c:514-617`, `get_futex_key`):
    checks 4-byte alignment (`-EINVAL`), user VA bounds (`-EFAULT`), and for shared futexes
    (`isPrivate = false`), write access (`canWrite`) vs read-only (`requireWrite = false` fails
    closed; `requireWrite = true` returns `-EFAULT`) vs unmapped (`-EFAULT`). -/
def futexKeyCheck (vaLim : Nat) (mem : Memory) (uaddr : BitVec 64)
    (isPrivate requireWrite : Bool) : FsResolve Unit :=
  if uaddr.toNat % 4 != 0 then
    .errno EINVAL
  else if !decide (uaddr.toNat + 4 ≤ vaLim) then
    .errno EFAULT
  else if isPrivate || mem.canWrite uaddr 4 then
    .ok ()
  else if requireWrite || !mem.allPerm (·.r) uaddr 4 then
    .errno EFAULT
  else
    .trap "unmodeled shared futex on non-writable memory"

/-- Decode the 32-bit `FUTEX_WAKE_OP` `val3` argument (`kernel/futex/waitwake.c:229-248`) into
    `(opCode, cmpCode, oparg, cmparg)`:
    - `opCode = (encodedOp & 0x70000000) >> 28`,
    - `cmpCode = (encodedOp & 0x0f000000) >> 24`,
    - `oparg` = 12-bit signed `(encodedOp >> 12) & 0xfff`, shifted (`1 << (oparg & 31)`) when
      `FUTEX_OP_OPARG_SHIFT << 28` (`0x80000000`) is set,
    - `cmparg` = 12-bit signed `encodedOp & 0xfff`. -/
def futexWakeOpDecode (encodedOp : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let opCode   := (encodedOp &&& 0x70000000#32) >>> 28
  let cmpCode  := (encodedOp &&& 0x0f000000#32) >>> 24
  let opargRaw := ((encodedOp >>> 12).truncate 12).signExtend 32
  let cmparg   := (encodedOp.truncate 12).signExtend 32
  let oparg    :=
    if (encodedOp &&& (FUTEX_OP_OPARG_SHIFT <<< 28)) != 0#32 then
      1#32 <<< (opargRaw &&& 31#32).toNat
    else
      opargRaw
  (opCode, cmpCode, oparg, cmparg)

/-- Compute the new 32-bit futex word for `FUTEX_WAKE_OP` (`arch_futex_atomic_op_inuser`,
    `arch/arm64/include/asm/futex.h:261-279`); returns `none` (`-ENOSYS`) for unknown `opCode`. -/
def futexWakeOpCompute (opCode oldVal oparg : BitVec 32) : Option (BitVec 32) :=
  if opCode == FUTEX_OP_SET then some oparg
  else if opCode == FUTEX_OP_ADD then some (oldVal + oparg)
  else if opCode == FUTEX_OP_OR then some (oldVal ||| oparg)
  else if opCode == FUTEX_OP_ANDN then some (oldVal &&& ~~~oparg)
  else if opCode == FUTEX_OP_XOR then some (oldVal ^^^ oparg)
  else none

/-- Evaluate the signed 32-bit `FUTEX_WAKE_OP` comparison (`kernel/futex/waitwake.c:256-271`);
    returns `none` (`-ENOSYS`) for unknown `cmpCode`. -/
def futexWakeOpCmp (cmpCode oldVal cmparg : BitVec 32) : Option Bool :=
  if cmpCode == FUTEX_OP_CMP_EQ then some (oldVal == cmparg)
  else if cmpCode == FUTEX_OP_CMP_NE then some (oldVal != cmparg)
  else if cmpCode == FUTEX_OP_CMP_LT then some (oldVal.slt cmparg)
  else if cmpCode == FUTEX_OP_CMP_LE then some (oldVal.sle cmparg)
  else if cmpCode == FUTEX_OP_CMP_GT then some (cmparg.slt oldVal)
  else if cmpCode == FUTEX_OP_CMP_GE then some (cmparg.sle oldVal)
  else none

/-- Serialize `numWords` 64-bit little-endian `cpumask_t` words masked to `[0, nrCpuIds)` bits,
    ensuring at least CPU 0 is active when `words` masks to all-zero (`cpumask_and(&p->cpus_mask,
    cpu_active_mask)` on a running thread always contains at least one active CPU). -/
def encodeSchedAffinityMask (nrCpuIds : Nat) (words : List (BitVec 64)) (numWords : Nat) :
    List (BitVec 8) :=
  let masked := (List.range numWords).map fun i =>
    let rem := nrCpuIds - i * 64
    let mask64 : BitVec 64 :=
      if rem == 0 then 0#64
      else if rem ≥ 64 then BitVec.allOnes 64
      else (1#64 <<< rem) - 1#64
    (words.getD i 0#64) &&& mask64
  let nonEmpty :=
    if masked.all (· == 0#64) then
      match masked with
      | [] => []
      | w0 :: ws => (w0 ||| 1#64) :: ws
    else
      masked
  nonEmpty.flatMap leBytes64

/-- `set_tid_address(tidptr)` (`kernel/fork.c:1866`): records `clear_child_tid`
    (`[INTENTIONAL_SCOPE]`: no-op in single-threaded execution without `CLONE_CHILD_CLEARTID`)
    without dereferencing `tidptr`, and always succeeds returning `SIM_TID = 1`. -/
def execSetTidAddress (_abi : SyscallAbi) (_args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  SyscallResult.retVal mem os SIM_TID

/-- `getpid()` (`kernel/sys.c:966`) and `gettid()` (`kernel/sys.c:979`): return `SIM_TID = 1`
    in the single-process, single-thread model (`[INTENTIONAL_SCOPE]`). -/
def execGetpid (_abi : SyscallAbi) (_args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  SyscallResult.retVal mem os SIM_TID

/-- Relational `sched_getaffinity(pid, cpusetsize, mask)` (`kernel/sched/syscalls.c:1278,1307`),
    non-deterministically quantifying over host CPU counts `nrCpuIds ∈ [1, 8192]`, active CPU
    mask words `words`, and optional `-ENOMEM` / `-EPERM` kernel refusals. -/
def execSchedGetaffinityRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) (post : SyscallResult → Prop) : Prop :=
  let pid   := args.a0.truncate 32
  let len32 := args.a1.truncate 32
  let mask  := args.a2
  let vaLim := abi.userVaLimit.toNat
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    post (SyscallResult.retVal mem os (-EINVAL))
  else
    ∃ nrCpuIds : Nat, 1 ≤ nrCpuIds ∧ nrCpuIds ≤ 8192 ∧
      if (len32 * 8#32).toNat < nrCpuIds then
        post (SyscallResult.retVal mem os (-EINVAL))
      else
        post (SyscallResult.retVal mem os (-ENOMEM)) ∨
        if pid.slt 0#32 then
          post (SyscallResult.retVal mem os (-ESRCH))
        else if pid != 0#32 && pid != 1#32 then
          post (SyscallResult.trap mem os "unmodeled sched_getaffinity pid")
        else
          post (SyscallResult.retVal mem os (-EPERM)) ∨
          let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
          let retlen := min len32.toNat cpumaskSize
          if !decide (mask.toNat + retlen ≤ vaLim) || !mem.canWrite mask retlen then
            if !decide (mask.toNat + retlen ≤ vaLim) || !mem.canWrite mask 1 then
              post (SyscallResult.retVal mem os EFAULT_RET)
            else
              post (SyscallResult.trap mem os "unmodeled sched_getaffinity partial-fault copy_to_user")
          else
            ∃ words : List (BitVec 64),
              let outBytes := encodeSchedAffinityMask nrCpuIds words (retlen / 8)
              post (SyscallResult.retVal (mem.writeBytes mask outBytes) os (BitVec.ofNat 64 retlen))

/-- `futex(uaddr, futex_op, val, ...)` (`kernel/futex/syscalls.c:108,191` ->
    `kernel/futex/waitwake.c:178` -> `kernel/futex/core.c:514`), modeled for `FUTEX_WAKE` (`1`)
    and `FUTEX_WAKE_PRIVATE` (`129`) in a single-process, single-thread environment. -/
def execFutex (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let uaddr := args.a0
  let op    := args.a1.truncate 32
  let vaLim := abi.userVaLimit.toNat
  if (op &&& 0xffffff7f#32) != FUTEX_WAKE then
    SyscallResult.trap mem os "unmodeled futex op"
  else if uaddr.toNat % 4 != 0 then
    SyscallResult.retVal mem os (-EINVAL)
  else if !decide (uaddr.toNat + 4 ≤ vaLim) then
    SyscallResult.retVal mem os EFAULT_RET
  else if (op &&& FUTEX_PRIVATE_FLAG) != 0#32 || mem.canWrite uaddr 4 then
    SyscallResult.retVal mem os 0#64
  else if !mem.allPerm (·.r) uaddr 4 then
    SyscallResult.retVal mem os EFAULT_RET
  else
    SyscallResult.trap mem os "unmodeled shared futex on non-writable memory"

/-- `umask(mask)` (`kernel/sys.c:1960`, `SYSCALL_DEFINE1(umask, int, mask)`):
    atomically replaces `os.fs.umask` with `mask & S_IRWXUGO` (`0o777`) and returns the previous
    mask. Always succeeds. -/
def execUmask (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let old := os.fs.umask
  let newMask := args.a0.truncate 16 &&& S_IRWXUGO
  SyscallResult.retVal mem (os.setFs (os.fs.setUmask newMask)) (old.zeroExtend 64)

/-- `sched_yield()` (`kernel/sched/syscalls.c:1503`, `do_sched_yield`): voluntary scheduler hint
    that leaves memory and OS state unchanged and always returns `0`. -/
def execSchedYield (_abi : SyscallAbi) (_args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  SyscallResult.retVal mem os 0#64

/-- `prctl` option `PR_SET_VMA` (`0x53564d41`, `include/uapi/linux/prctl.h:311`). -/
def PR_SET_VMA : BitVec 32 := 0x53564d41#32

/-- `PR_SET_VMA` sub-option `PR_SET_VMA_ANON_NAME` (`0`, `include/uapi/linux/prctl.h:312`). -/
def PR_SET_VMA_ANON_NAME : BitVec 64 := 0#64

/-- Maximum NUL-terminated buffer size for `PR_SET_VMA_ANON_NAME` (`ANON_VMA_NAME_MAX_LEN = 80`,
    `mm/madvise.c:2165`, `strndup_user(uname, 80)`). -/
def ANON_VMA_NAME_MAX_LEN : Nat := 80

/-- Whether ASCII byte `b` is accepted by `PR_SET_VMA_ANON_NAME` (`mm/madvise.c:2166-2172`:
    printable ASCII `0x20..0x7e` excluding `\\`, `` ` ``, `$`, `[`, `]`). -/
def isValidAnonVmaNameChar (b : BitVec 8) : Bool :=
  b.toNat > 0x1f && b.toNat < 0x7f &&
  b != 0x5c#8 && b != 0x60#8 && b != 0x24#8 && b != 0x5b#8 && b != 0x5d#8

/-- Scan a NUL-terminated user C-string up to `fuel` bytes (including NUL), matching Linux
    `strndup_user(uname, ANON_VMA_NAME_MAX_LEN)` (`mm/util.c:267-287`): returns `.errno EFAULT` on
    unreadable memory, `.trap` on lazy-free memory, `.errno EINVAL` when no NUL appears within
    `fuel` bytes, and `.ok bs` (the bytes before NUL) otherwise. -/
def readAnonVmaNameAux (m : Memory) (ptr : BitVec 64) : Nat → List (BitVec 8) → FsResolve (List (BitVec 8))
  | 0, _ => .errno EINVAL
  | fuel + 1, acc =>
    if !m.allPerm (·.r) ptr 1 then
      .errno EFAULT
    else if !m.canRead ptr 1 then
      .trap "prctl anon vma name in lazy-free memory"
    else
      let b := m.read8 ptr
      if b == 0#8 then .ok acc.reverse
      else readAnonVmaNameAux m (ptr + 1#64) fuel (b :: acc)

/-- Relational `prctl(option, arg2, arg3, arg4, arg5)` (`kernel/sys.c:2827` `SYSCALL_DEFINE5(prctl)`),
    modeled for `PR_SET_VMA` (`0x53564d41`) / `PR_SET_VMA_ANON_NAME` (`0`, `mm/madvise.c:2165-2244`).
    Because `/proc/self/maps` VMA names are unmodeled and `CONFIG_ANON_VMA_NAME` may be either
    enabled or disabled (`include/linux/mm.h:5374` returns `-EINVAL` when disabled),
    `PR_SET_VMA_ANON_NAME` relationally permits both the `CONFIG_ANON_VMA_NAME=n` (`-EINVAL`) and
    `CONFIG_ANON_VMA_NAME=y` outcomes without modifying memory or OS state.
    `[INTENTIONAL_SCOPE]`: all other `prctl` options fail closed with `.Exception`. -/
def execPrctlRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let option := args.a0.truncate 32
  if option != PR_SET_VMA then
    post (SyscallResult.trap mem os "unmodeled prctl option")
  else if args.a1 != PR_SET_VMA_ANON_NAME then
    post (SyscallResult.retVal mem os (-EINVAL))
  else
    -- Linux `madvise_set_anon_name` (`mm/madvise.c:2175-2211`) does NOT call `untagged_addr` on
    -- `addr`: `range.start = start` uses the raw 64-bit register value directly.
    let rawStart := args.a2
    let addr     := rawStart
    let len      := args.a3.toNat
    let namePtr  := args.a4
    let pageSize := 4096
    let size     := (len + (pageSize - 1)) / pageSize * pageSize
    let vaLim    := abi.userVaLimit.toNat
    let checkRange : Prop :=
      if rawStart.toNat % pageSize != 0 || !decide (len ≤ 2 ^ 64 - pageSize) ||
          !decide (rawStart.toNat + size < 2 ^ 64) then
        post (SyscallResult.retVal mem os (-EINVAL))
      else if len == 0 then
        post (SyscallResult.retVal mem os 0#64) ∨
        post (SyscallResult.retVal mem os (-EINVAL))
      else if !decide (addr.toNat + size ≤ vaLim) then
        post (SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME range exceeds user VA space")
      else if !mem.allPerm (fun p => !p.frozen) addr size then
        post (SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on frozen memory")
      else if !mem.allPerm (·.mapped) addr size then
        if mem.canMap addr size then
          post (SyscallResult.retVal mem os (-ENOMEM)) ∨
          post (SyscallResult.retVal mem os (-EINVAL))
        else
          post (SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on partially mapped range")
      else if !mem.allAnon addr size then
        post (SyscallResult.retVal mem os (-EBADF)) ∨
        post (SyscallResult.retVal mem os (-EINVAL))
      else
        post (SyscallResult.retVal mem os 0#64) ∨
        post (SyscallResult.retVal mem os (-EINVAL)) ∨
        post (SyscallResult.retVal mem os (-ENOMEM)) ∨
        post (SyscallResult.retVal mem os (-EAGAIN))
    if namePtr == 0#64 then
      checkRange
    else
      -- `set_anon_vma_name` (`mm/madvise.c:2224-2238`) allocates `strndup_user` and
      -- `anon_vma_name_alloc` before calling `madvise_set_anon_name`, so `-ENOMEM` can be
      -- returned before range validation whenever `uname != NULL`.
      match readAnonVmaNameAux mem namePtr ANON_VMA_NAME_MAX_LEN [] with
      | .trap msg => post (SyscallResult.trap mem os msg)
      | .errno err =>
        post (SyscallResult.retVal mem os (-err)) ∨
        post (SyscallResult.retVal mem os (-EINVAL)) ∨
        post (SyscallResult.retVal mem os (-ENOMEM))
      | .ok bs =>
        if !bs.all isValidAnonVmaNameChar then
          post (SyscallResult.retVal mem os (-EINVAL)) ∨
          post (SyscallResult.retVal mem os (-ENOMEM))
        else
          checkRange ∨ post (SyscallResult.retVal mem os (-ENOMEM))

namespace Syscall

/-- ISA-neutral dispatch table for the `Misc` family (`set_tid_address`, `futex`,
    `sched_getaffinity`, `sched_yield`, `prctl`, `getpid`, `gettid`). -/
def miscTable (nrs : MiscNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.setTidAddress,    SyscallHandlerRel.ofFn execSetTidAddress),
   (nrs.futex,            SyscallHandlerRel.ofFn execFutex),
   (nrs.schedGetaffinity, execSchedGetaffinityRel),
   (nrs.schedYield,       SyscallHandlerRel.ofFn execSchedYield),
   (nrs.prctl,            execPrctlRel),
   (nrs.getpid,           SyscallHandlerRel.ofFn execGetpid),
   (nrs.gettid,           SyscallHandlerRel.ofFn execGetpid)]

end Syscall

end AsmCore
