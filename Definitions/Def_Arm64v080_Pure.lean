/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Pure.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.Def_Arm64v080_Pure_Align
public import Definitions.Def_Arm64v080_Pure_Bytes
public import Definitions.Def_Arm64v080_Pure_Ascii

/-!
# Trusted Pure Definitions Umbrella (`Arm64.Trusted.Pure`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only barrel module,
  0 theorems).
- **Purpose**: Re-exports pure bitvector/word, byte-encoding, alignment, and ASCII definitions from
  the trusted semantics that untrusted `Proofs/Pure/` and `ProofLib/Pure/` modules may reference
  without importing AArch64 ISA/Process state or program logic (`D10.A`).
-/

@[expose] public section
