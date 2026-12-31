/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/ISA/CpuProfile.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Pure_CacheLine

/-!
# AArch64 Hardware CPU Profile & Optional Feature Flags (`Arm64.Trusted.ISA.CpuProfile`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems, 0 OS/Linux imports).
- **Purpose & Key Exports**: Defines `SveVl` (architectural power-of-two SVE vector lengths
  `128..2048` bits) and `CpuProfile` capturing every fixed-before-execution AArch64 hardware
  property carried on `CpuState`:
  1. Hardware cache-line and `DC ZVA` block granules (`zvaGranule`, `cacheLine` governing
     `DCZID_EL0`, `CTR_EL0`, `DC ZVA`, `DC CVAU`, `IC IVAU`).
  2. Silicon-fixed `FPCR` `ImpDefBool` floating-point exception trap-enable bit support
     (`fpcrTrapIoe`, `fpcrTrapDze`, `fpcrTrapOfe`, `fpcrTrapUfe`, `fpcrTrapIxe`, `fpcrTrapIde`).
  3. Architectural optional ISA extensions (`FEAT_LSE`, `FEAT_CRC32`, `FEAT_RDM`, `FEAT_AES`,
     `FEAT_PMULL`, `FEAT_SHA1`, `FEAT_SHA256`, `FEAT_SHA512`, `FEAT_SHA3`, `FEAT_FP16`,
     `FEAT_DotProd`, `FEAT_LRCPC`, `FEAT_LRCPC2`, `FEAT_DIT`, `FEAT_SVE`, `FEAT_SVE2`) and the
     boot-configured SVE vector length (`sveVl`).
  4. `CpuProfile.Valid` enforcing only the minimal ARM ARM feature-implication invariants
     (`pmull → aes`, `sha512 → sha256`, `lrcpc2 → lrcpc`, `sve2 → sve`), Linux `AT_HWCAP` /
     `AT_HWCAP2` consistency helpers (`hwcap`, `hwcap2`, `hwcapMatches`), and realistic hardware
     presets (`baseline`, `armv8_1`, `appleM4`, `androidArmv9`, `neoverseV2`, `neoverseV1`).
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64

open AsmCore (CacheLineSize)

/-- Architectural SVE vector length (`ZCR_EL1.LEN[3:0]`, power-of-two values from 128 to 2048 bits)
    configured before program execution (`sve_default_vector_length`, capped by hardware support).
    Whole-binary specifications quantify universally over `cpu.sveVl`, so verified SVE programs must
    be vector-length agnostic across all architectural power-of-two vector lengths. -/
inductive SveVl where
  /-- 128-bit vector length (`16` bytes, `ZCR_EL1.LEN = 0`). -/
  | vl128
  /-- 256-bit vector length (`32` bytes, `ZCR_EL1.LEN = 1`). -/
  | vl256
  /-- 512-bit vector length (`64` bytes, `ZCR_EL1.LEN = 3`). -/
  | vl512
  /-- 1024-bit vector length (`128` bytes, `ZCR_EL1.LEN = 7`). -/
  | vl1024
  /-- 2048-bit vector length (`256` bytes, `ZCR_EL1.LEN = 15`). -/
  | vl2048
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SveVl

/-- Architectural `ZCR_EL1.LEN[3:0]` selector (`VL = 128 * (vlLen.toNat + 1)` bits). -/
def toVlLen : SveVl → BitVec 4
  | .vl128  => 0#4
  | .vl256  => 1#4
  | .vl512  => 3#4
  | .vl1024 => 7#4
  | .vl2048 => 15#4

/-- Vector length `VL` in bits (`128`, `256`, `512`, `1024`, or `2048`). -/
def bits : SveVl → Nat
  | .vl128  => 128
  | .vl256  => 256
  | .vl512  => 512
  | .vl1024 => 1024
  | .vl2048 => 2048

/-- Vector length `VL` in bytes (`16`, `32`, `64`, `128`, or `256`). -/
def bytes : SveVl → Nat
  | .vl128  => 16
  | .vl256  => 32
  | .vl512  => 64
  | .vl1024 => 128
  | .vl2048 => 256

end SveVl

/-- Architectural AArch64 CPU hardware profile fixed before program execution and carried on
    `CpuState` (and process-wide `SharedState`). Baseline ARMv8.0-A (`FEAT_FP`, `FEAT_AdvSIMD`,
    core A64 integer, load/store, LL/SC, and barrier instructions) is always enabled; every
    optional hardware property and ISA extension is configured here. -/
structure CpuProfile where
  -- Cache-line and zero-block granules (`DCZID_EL0`, `CTR_EL0`)
  /-- Hardware `DC ZVA` zero-block granule (`DCZID_EL0.BS`, `DZP = 0`), `64` or `128` bytes. -/
  zvaGranule   : CacheLineSize := .b64
  /-- Hardware minimum cache-line granule (`CTR_EL0.{DminLine,IminLine,CWG,ERG}`), `64` or `128` bytes. -/
  cacheLine    : CacheLineSize := .b64
  -- `FPCR` `ImpDefBool` exception trap-enable support (`FPCR[15, 12:8]`: RAZ/WI when `false`, R/W when `true`)
  /-- `FPCR.IOE` (bit 8): Invalid Operation FP exception trap-enable implemented. -/
  fpcrTrapIoe  : Bool := false
  /-- `FPCR.DZE` (bit 9): Divide by Zero FP exception trap-enable implemented. -/
  fpcrTrapDze  : Bool := false
  /-- `FPCR.OFE` (bit 10): Overflow FP exception trap-enable implemented. -/
  fpcrTrapOfe  : Bool := false
  /-- `FPCR.UFE` (bit 11): Underflow FP exception trap-enable implemented. -/
  fpcrTrapUfe  : Bool := false
  /-- `FPCR.IXE` (bit 12): Inexact FP exception trap-enable implemented. -/
  fpcrTrapIxe  : Bool := false
  /-- `FPCR.IDE` (bit 15): Input Denormal FP exception trap-enable implemented. -/
  fpcrTrapIde  : Bool := false
  -- ARMv8.0 optional / ARMv8.1 mandatory extensions
  /-- `FEAT_LSE` (`HWCAP_ATOMICS`, bit 8): `CAS*`, `CASP*`, `SWP*`, `LD<op>*`, `ST<op>*`. -/
  lse          : Bool := false
  /-- `FEAT_CRC32` (`HWCAP_CRC32`, bit 7): `CRC32{B,H,W,X}`, `CRC32C{B,H,W,X}`. -/
  crc32        : Bool := false
  /-- `FEAT_RDM` (`HWCAP_ASIMDRDM`, bit 12): `SQRDMLAH`, `SQRDMLSH`. -/
  rdm          : Bool := false
  -- Cryptographic extensions
  /-- `FEAT_AES` (`HWCAP_AES`, bit 3): `AESE`, `AESD`, `AESMC`, `AESIMC`. -/
  aes          : Bool := false
  /-- `FEAT_PMULL` (`HWCAP_PMULL`, bit 4): 64-bit `PMULL`/`PMULL2` (requires `FEAT_AES`). -/
  pmull        : Bool := false
  /-- `FEAT_SHA1` (`HWCAP_SHA1`, bit 5): `SHA1{C,P,M,H,SU0,SU1}`. -/
  sha1         : Bool := false
  /-- `FEAT_SHA256` (`HWCAP_SHA2`, bit 6): `SHA256{H,H2,SU0,SU1}`. -/
  sha256       : Bool := false
  /-- `FEAT_SHA512` (`HWCAP_SHA512`, bit 21): `SHA512{H,H2,SU0,SU1}` (requires `FEAT_SHA256`). -/
  sha512       : Bool := false
  /-- `FEAT_SHA3` (`HWCAP_SHA3`, bit 17): `EOR3`, `BCAX`, `RAX1`, `XAR`. -/
  sha3         : Bool := false
  -- SIMD/FP, memory-ordering, and timing extensions
  /-- `FEAT_FP16` (`HWCAP_FPHP | HWCAP_ASIMDHP`, bits 9..10): half-precision FP operations. -/
  fp16         : Bool := false
  /-- `FEAT_DotProd` (`HWCAP_ASIMDDP`, bit 20): AdvSIMD `SDOT`, `UDOT`. -/
  dotprod      : Bool := false
  /-- `FEAT_LRCPC` (`HWCAP_LRCPC`, bit 15): `LDAPR{,B,H}`. -/
  lrcpc        : Bool := false
  /-- `FEAT_LRCPC2` (`HWCAP_ILRCPC`, bit 26): `LDAPUR*`, `STLUR*` (requires `FEAT_LRCPC`). -/
  lrcpc2       : Bool := false
  /-- `FEAT_DIT` (`HWCAP_DIT`, bit 24): `MRS`/`MSR DIT` and `MSR DIT, #imm4`. -/
  dit          : Bool := false
  -- Scalable Vector Extension (`FEAT_SVE`, `FEAT_SVE2`) and boot-configured vector length
  /-- `FEAT_SVE` (`HWCAP_SVE`, bit 22): base SVE instructions. -/
  sve          : Bool := false
  /-- `FEAT_SVE2` (`HWCAP2_SVE2`, bit 1): SVE2 instructions (requires `FEAT_SVE`). -/
  sve2         : Bool := false
  /-- Architectural SVE vector length (`ZCR_EL1.LEN[3:0]`, `128..2048` bits). -/
  sveVl        : SveVl := .vl128
  deriving DecidableEq, Repr, Inhabited, BEq

namespace CpuProfile

/-- Minimal ARM ARM architectural feature-implication invariants on `CpuProfile`:
    - `FEAT_PMULL` extends `FEAT_AES` (`ID_AA64ISAR0_EL1.AES = 0b0010`),
    - `FEAT_SHA512` extends `FEAT_SHA256` (`ID_AA64ISAR0_EL1.SHA2 = 0b0010`),
    - `FEAT_LRCPC2` extends `FEAT_LRCPC` (`ID_AA64ISAR1_EL1.LRCPC = 0b0010`),
    - `FEAT_SVE2` requires `FEAT_SVE`.
    All other hardware properties (`zvaGranule`, `cacheLine`, `fpcrTrap*`, `sveVl`, and optional
    extension booleans) remain unconstrained so whole-binary specifications cover every valid
    silicon configuration and runtime-dispatched path. -/
def Valid (p : CpuProfile) : Prop :=
  (p.pmull = true → p.aes = true) ∧
  (p.sha512 = true → p.sha256 = true) ∧
  (p.lrcpc2 = true → p.lrcpc = true) ∧
  (p.sve2 = true → p.sve = true)

instance (p : CpuProfile) : Decidable p.Valid :=
  inferInstanceAs (Decidable
    ((p.pmull = true → p.aes = true) ∧
     (p.sha512 = true → p.sha256 = true) ∧
     (p.lrcpc2 = true → p.lrcpc = true) ∧
     (p.sve2 = true → p.sve = true)))

/-- Baseline ARMv8.0-A profile (`FEAT_FP` + `FEAT_AdvSIMD`, 64-byte cache/ZVA granules,
    no optional extensions enabled, and RAZ/WI `FPCR` trap-enable bits). -/
def baseline : CpuProfile := {}

/-- ARMv8.1-A profile (`baseline` + `FEAT_LSE`, `FEAT_CRC32`, `FEAT_RDM`). -/
def armv8_1 : CpuProfile :=
  { lse   := true
    crc32 := true
    rdm   := true }

/-- Apple M4 class laptop/desktop silicon (ARMv9.2-A without SVE/SVE2: `FEAT_LSE`, `FEAT_CRC32`,
    `FEAT_RDM`, `FEAT_AES`, `FEAT_PMULL`, `FEAT_SHA1`, `FEAT_SHA256`, `FEAT_SHA512`, `FEAT_SHA3`,
    `FEAT_FP16`, `FEAT_DotProd`, `FEAT_LRCPC`, `FEAT_LRCPC2`, `FEAT_DIT`; 64-byte `DC ZVA` and
    minimum cache-line granules; RAZ/WI `FPCR` trap-enable bits). -/
def appleM4 : CpuProfile :=
  { armv8_1 with
    aes     := true
    pmull   := true
    sha1    := true
    sha256  := true
    sha512  := true
    sha3    := true
    fp16    := true
    dotprod := true
    lrcpc   := true
    lrcpc2  := true
    dit     := true }

/-- Modern Android ARMv9 flagship smartphone profile (Cortex-X/A class: `appleM4` features plus
    128-bit `FEAT_SVE` and `FEAT_SVE2`). -/
def androidArmv9 : CpuProfile :=
  { appleM4 with
    sve   := true
    sve2  := true
    sveVl := .vl128 }

/-- Modern Arm server silicon profile (Neoverse V2 / ARMv9.0-A server class: `appleM4` features
    plus 128-bit `FEAT_SVE` and `FEAT_SVE2`). -/
def neoverseV2 : CpuProfile :=
  { appleM4 with
    sve   := true
    sve2  := true
    sveVl := .vl128 }

/-- Wide-SVE Arm server silicon profile (Neoverse V1 / ARMv8.4-A server class: `appleM4` features
    plus 256-bit `FEAT_SVE` without `FEAT_SVE2`). -/
def neoverseV1 : CpuProfile :=
  { appleM4 with
    sve   := true
    sve2  := false
    sveVl := .vl256 }

/-- Whether 64-bit `FEAT_PMULL` is enabled (requires `FEAT_AES` per ARM ARM). -/
@[inline] def pmullEnabled (p : CpuProfile) : Bool :=
  p.aes && p.pmull

/-- Whether `FEAT_SHA512` is enabled (requires `FEAT_SHA256` per ARM ARM). -/
@[inline] def sha512Enabled (p : CpuProfile) : Bool :=
  p.sha256 && p.sha512

/-- Whether `FEAT_LRCPC2` is enabled (requires `FEAT_LRCPC` per ARM ARM). -/
@[inline] def lrcpc2Enabled (p : CpuProfile) : Bool :=
  p.lrcpc && p.lrcpc2

/-- Whether `FEAT_SVE2` is enabled (requires `FEAT_SVE` per ARM ARM). -/
@[inline] def sve2Enabled (p : CpuProfile) : Bool :=
  p.sve && p.sve2

/-- Helper: set bit `n` in a 32-bit word when `b = true`. -/
@[inline] def bit32 (b : Bool) (n : Nat) : BitVec 32 :=
  if b then 1#32 <<< n else 0#32

/-- Helper: set bit `n` in a 64-bit word when `b = true`. -/
@[inline] def bit64 (b : Bool) (n : Nat) : BitVec 64 :=
  if b then 1#64 <<< n else 0#64

/-- Silicon-implemented `FPCR` exception trap-enable bitmask (subset of `0x00009f00`):
    `IOE` (bit 8), `DZE` (bit 9), `OFE` (bit 10), `UFE` (bit 11), `IXE` (bit 12), `IDE` (bit 15). -/
def fpcrTrapEnableMask (p : CpuProfile) : BitVec 32 :=
  bit32 p.fpcrTrapIoe 8 |||
  bit32 p.fpcrTrapDze 9 |||
  bit32 p.fpcrTrapOfe 10 |||
  bit32 p.fpcrTrapUfe 11 |||
  bit32 p.fpcrTrapIxe 12 |||
  bit32 p.fpcrTrapIde 15

/-- `FPCR.FZ16` (bit 19, `0x00080000`) write mask: enabled iff `FEAT_FP16` (`p.fp16 = true`). -/
def fpcrFz16EnableMask (p : CpuProfile) : BitVec 32 :=
  bit32 p.fp16 19

/-- Complete per-CPU writable `FPCR` mask latched by `MSR FPCR, Xt`:
    baseline `[26:22]` (`0x07c00000`), `FZ16` bit 19 iff `p.fp16`, and silicon-implemented
    `ImpDefBool` trap-enable bits (`p.fpcrTrapEnableMask`). -/
def fpcrWriteMask (p : CpuProfile) : BitVec 32 :=
  0x07c00000#32 ||| p.fpcrFz16EnableMask ||| p.fpcrTrapEnableMask

/-- Bitmask of Linux `AT_HWCAP` bits governed by `CpuProfile`
    (`arch/arm64/include/uapi/asm/hwcap.h`: `FP`, `ASIMD`, `AES`, `PMULL`, `SHA1`, `SHA2`,
    `CRC32`, `ATOMICS`, `FPHP`, `ASIMDHP`, `ASIMDRDM`, `LRCPC`, `SHA3`, `ASIMDDP`, `SHA512`,
    `SVE`, `DIT`, `ILRCPC`). -/
def hwcapMask : BitVec 64 :=
  bit64 true 0 ||| bit64 true 1 ||| bit64 true 3 ||| bit64 true 4 |||
  bit64 true 5 ||| bit64 true 6 ||| bit64 true 7 ||| bit64 true 8 |||
  bit64 true 9 ||| bit64 true 10 ||| bit64 true 12 ||| bit64 true 15 |||
  bit64 true 17 ||| bit64 true 20 ||| bit64 true 21 ||| bit64 true 22 |||
  bit64 true 24 ||| bit64 true 26

/-- Linux `AT_HWCAP` bitmap exposed by `p` (matching `arch/arm64/include/uapi/asm/hwcap.h`).
    Baseline `HWCAP_FP` (bit 0) and `HWCAP_ASIMD` (bit 1) are always set. -/
def hwcap (p : CpuProfile) : BitVec 64 :=
  bit64 true 0 |||
  bit64 true 1 |||
  bit64 p.aes 3 |||
  bit64 p.pmullEnabled 4 |||
  bit64 p.sha1 5 |||
  bit64 p.sha256 6 |||
  bit64 p.crc32 7 |||
  bit64 p.lse 8 |||
  bit64 p.fp16 9 |||
  bit64 p.fp16 10 |||
  bit64 p.rdm 12 |||
  bit64 p.lrcpc 15 |||
  bit64 p.sha3 17 |||
  bit64 p.dotprod 20 |||
  bit64 p.sha512Enabled 21 |||
  bit64 p.sve 22 |||
  bit64 p.dit 24 |||
  bit64 p.lrcpc2Enabled 26

/-- Bitmask of Linux `AT_HWCAP2` bits governed by `CpuProfile` (`HWCAP2_SVE2`, bit 1). -/
def hwcap2Mask : BitVec 64 :=
  bit64 true 1

/-- Linux `AT_HWCAP2` bitmap exposed by `p` (matching `arch/arm64/include/uapi/asm/hwcap.h`). -/
def hwcap2 (p : CpuProfile) : BitVec 64 :=
  bit64 p.sve2Enabled 1

/-- Consistency between `p` and raw Linux `AT_HWCAP` / `AT_HWCAP2` words: every modeled feature
    bit agrees with `p`, while unmodeled feature bits remain unconstrained. -/
def hwcapMatches (p : CpuProfile) (hwcapVal hwcap2Val : BitVec 64) : Prop :=
  (hwcapVal &&& hwcapMask) = p.hwcap ∧
  (hwcap2Val &&& hwcap2Mask) = p.hwcap2

instance (p : CpuProfile) (hwcapVal hwcap2Val : BitVec 64) :
    Decidable (p.hwcapMatches hwcapVal hwcap2Val) :=
  inferInstanceAs (Decidable
    ((hwcapVal &&& hwcapMask) = p.hwcap ∧
     (hwcap2Val &&& hwcap2Mask) = p.hwcap2))

end CpuProfile

end Arm64
