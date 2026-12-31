/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/ISA.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_ISA_SveState
public import Definitions.Def_Arm64v101_ISA_SveSyntax
public import Definitions.Def_Arm64v101_ISA_Syntax
public import Definitions.Def_Arm64v101_ISA_SveDecode
public import Definitions.Def_Arm64v101_ISA_Decode
public import Definitions.Def_Arm64v101_ISA_Memory
public import Definitions.Def_Arm64v101_ISA_CpuProfile
public import Definitions.Def_Arm64v101_ISA_State
public import Definitions.Def_Arm64v101_ISA_Float
public import Definitions.Def_Arm64v101_ISA_SimdFp
public import Definitions.Def_Arm64v101_ISA_SveEvalMem
public import Definitions.Def_Arm64v101_ISA_SveEvalArith
public import Definitions.Def_Arm64v101_ISA_SveEvalFp
public import Definitions.Def_Arm64v101_ISA_SveEval
public import Definitions.Def_Arm64v101_ISA_Eval
public import Definitions.Def_Arm64v101_ISA_Semantics

/-!
# Pure Architectural AArch64 ISA Umbrella (`Arm64.Trusted.ISA`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems, 0 Linux syscall or OS-state imports).
- **Purpose & Key Exports**: Re-exports the OS-independent AArch64 A64 instruction syntax, decoder,
  3-bit `(r, w, x)` virtual memory (`Perm`, `VmMeta`, `Mem`), architectural CPU state (`CpuState`),
  IEEE-754 scalar floating-point semantics, single-instruction evaluator (`execInstPure`), and
  small-step operational semantics (`CpuProgram`, `Step`, `Steps`, `StepsUntil`).
-/

public section
