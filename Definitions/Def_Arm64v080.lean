/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
Also removed `import Arm64.Trusted.Surface.Ascii` (Surface syntax layer, not published).
No other change.
-/

module

-- Layer 0 (`Arm64/Trusted/Pure/`): pure bitvector, byte-encoding, alignment, and ASCII definitions (`D10.A`)
public import Definitions.Def_Arm64v080_Pure

-- Layer 1 (`Arm64/Trusted/ISA/`, `Linux/`, & `Syscalls/`): pure AArch64 ISA and Linux OS/syscall semantics
public import Definitions.Def_Arm64v080_ISA
public import Definitions.Def_Arm64v080_Linux_State
public import Definitions.Def_Arm64v080_Linux_Program
public import Definitions.Def_Arm64v080_Syscalls

-- Layer 2 (`Arm64/Trusted/Spec/AsciiNum`): text helpers for CLI process specifications
public import Definitions.Def_Arm64v080_Spec_AsciiNum

-- Layer 3 (`Arm64/Trusted/Surface/`): ASCII literal helpers (`ascii!`, `asciic!`, `asciiCode!`)

/-!
# `Arm64.Trusted`: Trusted Computing Base Umbrella (`Role::Spec`)

- **Layer / Role**: Trusted Computing Base (`Lib::Arm64`, `Role::Spec`, definitions only,
  0 theorems). Everything under `Arm64/Trusted/` is trusted; nothing here may import
  `ProofLib`, `Arm64.Testing`, or `CaseStudies`.
- **Purpose & Key Exports**: Re-exports `Arm64/Trusted/ISA/`, `Arm64/Trusted/Syscalls/`,
  `Arm64/Trusted/Spec/AsciiNum`, and `Arm64/Trusted/Surface/Ascii`
  (zero trusted program logic per `D3.A`).
  `Arm64.Trusted.Surface.IncludeBytes` and `Arm64.Trusted.Surface.FileBytes` (re-exported by
  `Arm64.Trusted.Process`) are imported only by binary/object specifications.
-/

public section
