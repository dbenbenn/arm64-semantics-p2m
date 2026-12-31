/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
Also removed `import Arm64.Trusted.Surface.FileBytes` (syntax layer, not published).
No other change.
-/

module

public import Definitions.Def_Arm64v101_Process_Types
public import Definitions.Def_Arm64v101_Process_Assumptions
public import Definitions.Def_Arm64v101_Process_Loader
public import Definitions.Def_Arm64v101_Process_Semantics
public import Definitions.Def_Arm64v101_Process_MtState
public import Definitions.Def_Arm64v101_Process_MtSignal
public import Definitions.Def_Arm64v101_Process_MtSemantics
public import Definitions.Def_Arm64v101_Process_SysSemantics
public import Definitions.Def_Arm64v101_Process_Effects

/-!
# Trusted Static ELF64 Process Semantics

Re-exports `Arm64.Trusted.Process.Types`, `Arm64.Trusted.Process.Assumptions`,
`Arm64.Trusted.Process.Loader`, `Arm64.Trusted.Process.Semantics`, and the compile-time
`file_bytes% "path" sha256 "<hex>"` elaborator (`Arm64.Trusted.Surface.FileBytes`). Kept separate
from `Arm64/Trusted.lean` so subroutine-level specifications do not depend on the whole-binary
ELF64 loader.

- **Note**: Program logic and per-atom placement/relocation infrastructure live outside the TCB in
  `ProofLib/`.
-/

@[expose] public section
