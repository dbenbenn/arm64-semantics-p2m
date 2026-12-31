/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Kernel/Exit.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux Process Termination `exit` & `exit_group` Syscalls (`AsmCore.Syscalls.Kernel.Exit`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `kernel/exit.c:1094` (`SYSCALL_DEFINE1(exit, int, error_code)` -> `do_exit`)
  - `kernel/exit.c:1138` (`SYSCALL_DEFINE1(exit_group, int, error_code)` -> `do_group_exit`)
-/

@[expose] public section

namespace AsmCore

/-- `exit(status)` (`kernel/exit.c:1094`) and `exit_group(status)` (`kernel/exit.c:1138`):
    masks `status` to its low 8 bits (`args.a0 &&& 0xff#64`, matching Linux
    `do_exit((error_code & 0xff) << 8)` and `WEXITSTATUS`).
    - `[INTENTIONAL_SCOPE]`: In the single-threaded process model, `exit` and `exit_group` have
      identical process-termination semantics. -/
def execExit (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  SyscallResult.halt mem os (.Exited (args.a0 &&& 0xff#64))

end AsmCore
