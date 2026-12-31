/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Kernel/Sys.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Sys
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Process Control, Identity, Futex Wake, and Affinity Syscalls (`Arm64.Trusted.Syscalls.Kernel.Sys`)

Linux AArch64 syscall numbers (`SYS_SET_TID_ADDRESS = 96`, `SYS_FUTEX = 98`,
`SYS_SCHED_GETAFFINITY = 123`, `SYS_UMASK = 166`, `SYS_GETPID = 172`, `SYS_GETTID = 178`),
re-exports of shared constants and mask encoders, and `State`-level adapters delegating to
`AsmCore.Syscalls.Kernel.Sys`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_set_tid_address` (`96`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_SET_TID_ADDRESS : BitVec 64 := 96#64

/-- Linux AArch64 `__NR_futex` (`98`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FUTEX : BitVec 64 := 98#64

/-- Linux AArch64 `__NR_sched_getaffinity` (`123`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_SCHED_GETAFFINITY : BitVec 64 := 123#64

/-- Linux AArch64 `__NR_sched_yield` (`124`, `include/uapi/asm-generic/unistd.h:345`). -/
def SYS_SCHED_YIELD : BitVec 64 := 124#64

/-- Linux AArch64 `__NR_umask` (`166`, `include/uapi/asm-generic/unistd.h:445`). -/
def SYS_UMASK : BitVec 64 := 166#64

/-- Linux AArch64 `__NR_prctl` (`167`, `include/uapi/asm-generic/unistd.h:447`). -/
def SYS_PRCTL : BitVec 64 := 167#64

/-- Linux AArch64 `__NR_getpid` (`172`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_GETPID : BitVec 64 := 172#64

/-- Linux AArch64 `__NR_gettid` (`178`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_GETTID : BitVec 64 := 178#64

export AsmCore (
  FUTEX_WAIT FUTEX_WAKE FUTEX_REQUEUE FUTEX_CMP_REQUEUE FUTEX_WAKE_OP
  FUTEX_WAIT_BITSET FUTEX_WAKE_BITSET FUTEX_PRIVATE_FLAG FUTEX_CLOCK_REALTIME
  FUTEX_WAKE_PRIVATE FUTEX_REQUEUE_PRIVATE FUTEX_CMP_REQUEUE_PRIVATE
  FUTEX_WAKE_OP_PRIVATE FUTEX_WAIT_BITSET_PRIVATE FUTEX_WAKE_BITSET_PRIVATE
  FUTEX_BITSET_MATCH_ANY
  FUTEX_OP_SET FUTEX_OP_ADD FUTEX_OP_OR FUTEX_OP_ANDN FUTEX_OP_XOR FUTEX_OP_OPARG_SHIFT
  FUTEX_OP_CMP_EQ FUTEX_OP_CMP_NE FUTEX_OP_CMP_LT FUTEX_OP_CMP_LE FUTEX_OP_CMP_GT FUTEX_OP_CMP_GE
  futexKeyCheck futexWakeOpDecode futexWakeOpCompute futexWakeOpCmp
  encodeSchedAffinityMask
  PR_SET_VMA PR_SET_VMA_ANON_NAME ANON_VMA_NAME_MAX_LEN
  isValidAnonVmaNameChar readAnonVmaNameAux
)

/-- `set_tid_address(tidptr)` (`SYS_SET_TID_ADDRESS = 96`). -/
def execSetTidAddress (s : State) : State :=
  liftHandler AsmCore.execSetTidAddress s

/-- `getpid()` (`SYS_GETPID = 172`) and `gettid()` (`SYS_GETTID = 178`). -/
def execGetpid (s : State) : State :=
  liftHandler AsmCore.execGetpid s

/-- Relational `sched_getaffinity(pid, cpusetsize, mask)` (`SYS_SCHED_GETAFFINITY = 123`). -/
def execSchedGetaffinityRel (s s' : State) : Prop :=
  liftRel AsmCore.execSchedGetaffinityRel s s'

/-- `sched_yield()` (`SYS_SCHED_YIELD = 124`). -/
def execSchedYield (s : State) : State :=
  liftHandler AsmCore.execSchedYield s

/-- Relational `prctl(option, arg2, arg3, arg4, arg5)` (`SYS_PRCTL = 167`). -/
def execPrctlRel (s s' : State) : Prop :=
  liftRel AsmCore.execPrctlRel s s'

/-- `futex(uaddr, futex_op, val, ...)` (`SYS_FUTEX = 98`). -/
def execFutex (s : State) : State :=
  liftHandler AsmCore.execFutex s

/-- `umask(mask)` (`SYS_UMASK = 166`). -/
def execUmask (s : State) : State :=
  liftHandler AsmCore.execUmask s

/-- Linux AArch64 syscall numbers for the `Misc` family. -/
def arm64MiscNrs : AsmCore.MiscNrs where
  setTidAddress    := SYS_SET_TID_ADDRESS
  futex            := SYS_FUTEX
  schedGetaffinity := SYS_SCHED_GETAFFINITY
  schedYield       := SYS_SCHED_YIELD
  prctl            := SYS_PRCTL
  getpid           := SYS_GETPID
  gettid           := SYS_GETTID

namespace Syscall

/-- Dispatch table for single-thread identity, futex-wake, scheduler, `prctl`, and CPU-affinity
    syscalls (`set_tid_address`, `futex`, `sched_getaffinity`, `sched_yield`, `prctl`, `getpid`,
    `gettid`). -/
def miscTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.miscTable arm64MiscNrs)

/-- Syscall dispatcher for `miscTable`. -/
def misc : SyscallRel := dispatch miscTable

end Syscall

end Arm64
