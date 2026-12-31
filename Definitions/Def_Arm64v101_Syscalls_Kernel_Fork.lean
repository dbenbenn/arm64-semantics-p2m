/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Kernel/Fork.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Fork
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux AArch64 Thread Creation (`clone`) UAPI & Helpers (`Arm64.Trusted.Syscalls.Kernel.Fork`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/asm-generic/unistd.h` (`__NR_clone = 220`)
  - `include/uapi/linux/sched.h`, `kernel/fork.c` (`CLONE_*`, `put_user` 4-byte TID writes)
- **Purpose & Key Exports**: Defines Linux AArch64 `SYS_CLONE = 220`, re-exports shared `CLONE_*`
  flags and `cloneFlagsUnsupported` / `cloneAllocAndPtid` from `AsmCore.Syscalls.Kernel.Fork`,
  and instantiates `validUserWrite4Addr` / `partialUserWrite4Addr` at `USER_VA_LIMIT`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_clone` (`220`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_CLONE : BitVec 64 := 220#64

export AsmCore (
  CLONE_VM CLONE_FS CLONE_FILES CLONE_SIGHAND CLONE_THREAD CLONE_SYSVSEM
  CLONE_SETTLS CLONE_PARENT_SETTID CLONE_CHILD_CLEARTID CLONE_DETACHED
  CLONE_THREAD_REQUIRED CLONE_SUPPORTED_MASK
  cloneFlagsUnsupported cloneAllocAndPtid
)

/-- Check if `addr` is a valid 4-byte writable AArch64 user address (no alignment requirement,
    matching AArch64 Linux `put_user(int, ...)`). -/
abbrev validUserWrite4Addr (mem : Memory) (addr : BitVec 64) : Bool :=
  AsmCore.validUserWrite4Addr USER_VA_LIMIT mem addr

/-- Check if any byte of `[addr, addr + 4)` within AArch64 user VA space has write permission
    (used to fail closed on page-straddling, VA-boundary-straddling, or `MADV_FREE` partial-fault
    4-byte `put_user` writes). -/
abbrev partialUserWrite4Addr (mem : Memory) (addr : BitVec 64) : Bool :=
  AsmCore.partialUserWrite4Addr USER_VA_LIMIT mem addr

end Arm64
