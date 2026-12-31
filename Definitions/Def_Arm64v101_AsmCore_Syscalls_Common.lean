/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Common.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Errno
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Abi
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Numbers

/-!
# Shared Syscall Constants, ABI, and Table Dispatcher (`AsmCore.Syscalls.Common`)

Re-exports Linux errno constants (`AsmCore.Syscalls.Include.Errno`) and the ISA-neutral syscall
ABI, result types, and table dispatcher (`AsmCore.Syscalls.Include.Abi`).
-/

@[expose] public section
