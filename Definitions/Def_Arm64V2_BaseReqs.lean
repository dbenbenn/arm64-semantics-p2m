/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.Def_Arm64V2_Cpu

/-!
# `Arm64.V2.baseReqs`: the capability bits v1's instructions need

For each instruction of v1's syntax (`Arm64.Instr`), the Linux capability bits without which it is
UNDEFINED at EL0. The table errs towards requiring more: every instruction that touches the
SIMD&FP registers, `FPCR` or `FPSR` requires both `HWCAP_FP` and `HWCAP_ASIMD`. (The architecture
implements the two together: `ID_AA64PFR0_EL1.AdvSIMD` must equal `.FP` apart from the
half-precision level.) Requiring too much only makes v2 fault where the machine would not, which
never makes a proved statement false. Requiring too little would.

Instructions in the hint space (`BTI`, `PACIASP`, ...) execute as `NOP` on every CPU and need nothing.
-/

@[expose] public section

namespace Arm64.V2

open Hwcap

/-- `HWCAP_FP` and `HWCAP_ASIMD`. -/
def fpsimd : List HwcapBit := [FP, ASIMD]

/-- Half-precision scalar arithmetic needs `HWCAP_FPHP` on top of `fpsimd`. Conversions between
half precision and other formats (`FCVT`, `FMOV` of an `H` register) need only `fpsimd`; v1
decodes them in the same classes, so they are carved out by opcode below. -/
def fpType (ftype : BitVec 2) (halfBase : Bool) : List HwcapBit :=
  if ftype = 3#2 && !halfBase then fpsimd ++ [FPHP] else fpsimd

/-- Capability bits needed by a v1 instruction. -/
def baseReqs : Arm64.Instr → List HwcapBit
  -- Base integer instructions that need an optional feature.
  | .crc32 .. => [CRC32]
  | .cas .. | .casp .. | .atomicRmw .. => [ATOMICS]
  | .ldapr .. => [LRCPC]
  | .ldapurStlur .. => [ILRCPC]
  -- `SB` is `DSB`-space CRm = 0, op2 = 7.
  | .barrier crm op2 => if crm = 0#4 && op2 = 7#3 then [SB] else []
  -- System registers: `FPCR`/`FPSR` need floating point.
  | .sysReg _ sysreg _ => if sysreg = 0x5a20#15 || sysreg = 0x5a21#15 then fpsimd else []
  -- SIMD&FP loads and stores, moves and arithmetic.
  | .ldrSimd .. | .strSimd .. | .ldrSimdLit .. | .ldpSimd .. | .stpSimd .. | .ldnpSimd ..
  | .stnpSimd .. | .st1SinglePost .. | .simdLdSt1Single .. | .simdLdSt1Multi ..
  | .simdLdStMulti .. | .simdLd1r .. => fpsimd
  -- `FMOV` general <-> SIMD&FP: the `H` forms (ftype = 3) need FEAT_FP16.
  | .fmovGprVec _ ftype _ _ _ _ => fpType ftype false
  -- `FCVT` (opcode 0001xx) between precisions is base FP even with a half-precision operand.
  | .fpDataProc1 ftype opcode _ _ => fpType ftype (opcode.extractLsb' 2 4 = 1#4)
  | .fpDataProc2 ftype .. | .fpCompare ftype .. | .fpImm ftype .. | .fpCondCompare ftype ..
  | .fpCondSelect ftype .. | .fpDataProc3 ftype .. | .fpFixedConv _ ftype .. => fpType ftype false
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl .. | .simdAddpScalar ..
  | .simdDupScalar .. | .simdThreeDiff .. => fpsimd
  -- `PMULL`/`PMULL2` on 64-bit lanes is FEAT_PMULL; on 8-bit lanes it is base Advanced SIMD.
  | .simdPmull _ is64 _ _ _ => if is64 then fpsimd ++ [PMULL] else fpsimd
  -- Cryptographic extensions.
  | .aes .. => fpsimd ++ [AES]
  -- Two-register SHA: `SHA1H`, `SHA1SU1` (SHA1); `SHA256SU0` (SHA2).
  | .cryptoSha2Reg opcode _ _ => if opcode = 2#5 then fpsimd ++ [SHA2] else fpsimd ++ [SHA1]
  -- Three-register SHA: opcodes 0-3 `SHA1C/P/M/SU0` (SHA1); 4-6 `SHA256H/H2/SU1` (SHA2).
  | .cryptoSha3Reg opcode _ _ _ => if opcode.toNat < 4 then fpsimd ++ [SHA1] else fpsimd ++ [SHA2]
  | .cryptoSha512Reg2 .. => fpsimd ++ [SHA512]
  -- `SHA512H/H2/SU1` (SHA512); opcode 3 is `RAX1` (SHA3).
  | .cryptoSha512Reg3 opcode _ _ _ => if opcode = 3#2 then fpsimd ++ [SHA3] else fpsimd ++ [SHA512]
  | .cryptoSha3FourReg .. | .cryptoXar .. => fpsimd ++ [SHA3]
  | _ => []

end Arm64.V2
