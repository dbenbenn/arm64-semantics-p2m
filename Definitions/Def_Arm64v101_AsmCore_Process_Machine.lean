/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/Machine.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Types

/-!
# Abstract ELF Process Machine Interface (`AsmCore.Process.Machine`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Defines `Machine`, the architecture-independent operational interface
  consumed by `AsmCore.Process.Semantics` (`ElfRunsTo`, `ElfPartialRunsTo`, `ElfCorrect`,
  `ElfSafe`).
-/

@[expose] public section

namespace AsmCore.Process

/-- Abstract operational interface of an ELF64 Linux user-space machine, instantiable by any
    concrete ISA backend (such as AArch64). -/
structure Machine where
  State : Type
  Program : Type
  defaultProg : Program
  Step : Program → State → State → Prop
  Steps : Program → State → State → Prop
  StepReaches : Program → (State → Prop) → State → Prop
  Effect : Type := Unit
  StepsTrace : Program → State → State → List Effect → Prop := fun prog s1 s2 _ => Steps prog s1 s2
  StepReachesTrace : Program → (State → List Effect → Prop) → State → List Effect → Prop :=
    fun prog done s tr => StepReaches prog (fun sf => done sf tr) s
  statusOf : State → ExecStatus
  osOf : State → LinuxOsState
  parseElf : List (BitVec 8) → Except String ElfImage
  loadState : ElfImage → ProcessInputs → Except String State
  inputsValid : ProcessInputs → Prop

end AsmCore.Process
