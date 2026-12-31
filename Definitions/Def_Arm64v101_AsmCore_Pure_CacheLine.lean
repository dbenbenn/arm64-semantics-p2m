/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Pure/CacheLine.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

/-!
# Hardware Cache-Line & Zero-Block Granule (`AsmCore.Pure.CacheLine`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `Init`-only definitions,
  0 theorems).
- **Purpose & Key Exports**: Defines `CacheLineSize` (`b64` | `b128`), parameterizing hardware
  cache-maintenance and `DC ZVA` block granules across realistic modern laptop, mobile, and server
  AArch64 silicon.
-/

@[expose] public section

namespace AsmCore

/-- Hardware cache-line / `DC ZVA` block granule (`64` or `128` bytes), covering modern laptop,
    phone, and server AArch64 hardware (e.g., Apple M-series, Android Cortex-A/X, and
    Neoverse / server cores). Whole-binary specifications quantify universally over
    `ProcessInit.zvaGranule` and `ProcessInit.cacheLine` so verified binaries reading
    `DCZID_EL0` / `CTR_EL0` or issuing `DC ZVA` / `DC CVAU` / `IC IVAU` are sound across
    all modeled granules. -/
inductive CacheLineSize where
  /-- 64-byte granule (`2^4` 32-bit words; `DCZID_EL0.BS` / `CTR_EL0.{D,I}minLine = 4`). -/
  | b64
  /-- 128-byte granule (`2^5` 32-bit words; `DCZID_EL0.BS` / `CTR_EL0.{D,I}minLine = 5`). -/
  | b128
  deriving DecidableEq, Repr, Inhabited, BEq

namespace CacheLineSize

/-- `log2` of the granule size in 32-bit words (`4` for 64B, `5` for 128B), matching
    `DCZID_EL0.BS`, `CTR_EL0.DminLine`, `CTR_EL0.IminLine`, `CTR_EL0.CWG`, and `CTR_EL0.ERG`. -/
@[inline] def log2Words : CacheLineSize → Nat
  | .b64  => 4
  | .b128 => 5

/-- Granule size in bytes (`64` or `128`). -/
@[inline] def bytes : CacheLineSize → Nat
  | .b64  => 64
  | .b128 => 128

/-- Granule size in 16-byte quadwords (`4` for 64B, `8` for 128B). -/
@[inline] def quads : CacheLineSize → Nat
  | .b64  => 4
  | .b128 => 8

/-- Alignment bitmask clearing the low `log2(bytes)` offset bits (`~~~63#64` or `~~~127#64`). -/
@[inline] def alignMask : CacheLineSize → BitVec 64
  | .b64  => ~~~63#64
  | .b128 => ~~~127#64

end CacheLineSize

end AsmCore
