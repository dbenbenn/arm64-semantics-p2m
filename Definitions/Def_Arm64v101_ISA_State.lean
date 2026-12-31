/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/ISA/State.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_ExecStatus
public import Definitions.Def_Arm64v101_AsmCore_Pure_CacheLine
public import Definitions.Def_Arm64v101_ISA_Syntax
public import Definitions.Def_Arm64v101_ISA_Memory
public import Definitions.Def_Arm64v101_ISA_CpuProfile
public import Definitions.Def_Arm64v101_ISA_SveState

/-!
# ARM64 Architectural Machine State (`Arm64.CpuState`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Pure architectural AArch64 CPU state (`CpuState OsExt VmExt`,
  defaulting to `OsExt := Unit`, `VmExt := Unit`), register files (`RegFile`, `VRegFile`),
  condition flags (`PState`), `FPSR` exception/saturation masks (`fpsr*`), execution status
  (`ExecStatus`), and architectural accessors/mutators (`readReg64`/`writeReg64`, `readReg32`/
  `writeReg32`, `readReg`/`writeReg`, `readVReg*`/`writeVReg*`, `advancePC`, `setPC`, `setPState`,
  `setFpsr`, `orFpsr`, `setDit`, `setMem`, `setStatus`, `exclWillFail`, `stepExclOracle`,
  `spAligned`).
- **OS Extension**: Operating-system-specific state (such as Linux `FsState`, signal
  dispositions, `brk`, `trace`, and `physMemAvail`) lives outside `Arm64.Trusted.ISA` in an
  OS-extension record supplied as `OsExt` (for Linux, see `Arm64/Trusted/Linux/State.lean`).
-/

@[expose] public section

namespace Arm64

export AsmCore (PState)

namespace PState
export AsmCore.PState (mk n z c v zero ofBits4 ext ext_iff)
end PState

/-- General-purpose register file (`X0..X30`, indexed by `BitVec 5`). -/
@[ext]
structure RegFile where
  regs : BitVec 5 → BitVec 64

namespace RegFile

/-- The default `RegFile` holds zero in every register. -/
instance : Inhabited RegFile := ⟨{ regs := fun _ => 0#64 }⟩

/-- The all-zero general-purpose register file. -/
def empty : RegFile := { regs := fun _ => 0#64 }

/-- Read general-purpose register `idx`. Note this is the raw indexed read; `XZR`/`SP`
    disambiguation happens in `CpuState.readReg64`. -/
def read (rf : RegFile) (idx : BitVec 5) : BitVec 64 :=
  rf.regs idx

/-- Write general-purpose register `idx`. Note this is the raw indexed write; `XZR`/`SP`
    disambiguation happens in `CpuState.writeReg64`. -/
def write (rf : RegFile) (idx : BitVec 5) (val : BitVec 64) : RegFile :=
  { regs := fun i => if i = idx then val else rf.regs i }

end RegFile

/-- 128-bit SIMD/FP register file (`V0..V31` / `Q0..Q31` / `D0..D31` / `S0..S31` / `H0..H31` / `B0..B31`, indexed by `BitVec 5`). -/
@[ext]
structure VRegFile where
  regs : BitVec 5 → BitVec 128

namespace VRegFile

/-- The default `VRegFile` holds zero in every SIMD/FP register. -/
instance : Inhabited VRegFile := ⟨{ regs := fun _ => 0#128 }⟩

/-- The all-zero SIMD/FP register file. -/
def empty : VRegFile := { regs := fun _ => 0#128 }

/-- Read the full 128 bits of SIMD/FP register `idx`. -/
def read (vf : VRegFile) (idx : BitVec 5) : BitVec 128 :=
  vf.regs idx

/-- Write the full 128 bits of SIMD/FP register `idx`. -/
def write (vf : VRegFile) (idx : BitVec 5) (val : BitVec 128) : VRegFile :=
  { regs := fun i => if i = idx then val else vf.regs i }

end VRegFile

export AsmCore (ExecStatus CacheLineSize)

namespace ExecStatus
export AsmCore.ExecStatus (Running Halted Exited Signaled Panicked OutOfMemory Exception)
end ExecStatus

/-- Local exclusive reservation monitor set by `LDXR*`/`LDXP*` and cleared by `STXR*`/`STXP*`,
    `CLREX`, `SVC #0`, same-thread memory stores, or (in multi-threaded execution) another thread's
    write to the reserved range. -/
structure ExclMonitor where
  addr : BitVec 64
  size : Nat
  deriving DecidableEq, Repr

/-- Modeled `FPSR` mask (`0x0800009f`): cumulative IEEE 754 exception flags
    `IOC` (bit 0), `DZC` (bit 1), `OFC` (bit 2), `UFC` (bit 3), `IXC` (bit 4),
    `IDC` (bit 7), and cumulative SIMD saturation flag `QC` (bit 27).
    All other bits (`[6:5]`, `[26:8]`, and AArch32-only `NZCV` `[31:28]`) are `RES0`. -/
def fpsrMask : BitVec 32 := 0x0800009f#32

/-- `FPSR.IOC` (bit 0): Invalid Operation cumulative exception flag. -/
def fpsrIOC : BitVec 32 := 0x00000001#32

/-- `FPSR.DZC` (bit 1): Divide by Zero cumulative exception flag. -/
def fpsrDZC : BitVec 32 := 0x00000002#32

/-- `FPSR.OFC` (bit 2): Overflow cumulative exception flag. -/
def fpsrOFC : BitVec 32 := 0x00000004#32

/-- `FPSR.UFC` (bit 3): Underflow cumulative exception flag. -/
def fpsrUFC : BitVec 32 := 0x00000008#32

/-- `FPSR.IXC` (bit 4): Inexact cumulative exception flag. -/
def fpsrIXC : BitVec 32 := 0x00000010#32

/-- `FPSR.IDC` (bit 7): Input Denormal cumulative exception flag. -/
def fpsrIDC : BitVec 32 := 0x00000080#32

/-- `FPSR.QC` (bit 27): Cumulative SIMD saturation flag. -/
def fpsrQC : BitVec 32 := 0x08000000#32

/-- Baseline architecturally required `FPCR` control bits (`0x07c00000`): `AHP` (bit 26), `DN`
    (bit 25), `FZ` (bit 24), and `RMode` (bits `[23:22]`). Always latched deterministically on
    `MSR FPCR, Xt` on every ARMv8.0-A+ CPU. -/
def fpcrArchMask : BitVec 32 := 0x07c00000#32

/-- `FPCR.FZ16` bit (`0x00080000`, bit 19): half-precision flush-to-zero control bit. Latched when
    `FEAT_FP16` (`CpuProfile.fp16 = true`) is implemented and `RES0` (RAZ/WI) when `fp16 = false`. -/
def fpcrFz16Mask : BitVec 32 := 0x00080000#32

/-- `FPCR` floating-point exception trap-enable bits (`0x00009f00`): `IDE` (bit 15), `IXE`
    (bit 12), `UFE` (bit 11), `OFE` (bit 10), `DZE` (bit 9), and `IOE` (bit 8). Per ARM ASL
    `FPCR`, each bit is `ImpDefBool` (either RAZ/WI when untrapped or R/W when FP trapping is
    implemented). -/
def fpcrTrapMask : BitVec 32 := 0x00009f00#32

/-- Unmodeled `FPCR` extension control bits (`0x00002007`): `FEAT_AFP` (`FIZ` bit 0, `AH` bit 1,
    `NEP` bit 2) and `FEAT_EBF16` (`EBF` bit 13). Writing any of these bits non-zero via
    `MSR FPCR, Xt` fails closed rather than silently discarding them as RAZ/WI. -/
def fpcrUnsupportedExtMask : BitVec 32 := 0x00002007#32

/-- Maximum modeled `FPCR` writable control-bit mask
    (`fpcrArchMask ||| fpcrFz16Mask ||| fpcrTrapMask = 0x07c89f00`):
    `AHP` (bit 26), `DN` (bit 25), `FZ` (bit 24), `RMode` (bits `[23:22]`), `FZ16` (bit 19,
    gated on `FEAT_FP16`), `IDE` (bit 15), `IXE` (bit 12), `UFE` (bit 11), `OFE` (bit 10), `DZE`
    (bit 9), and `IOE` (bit 8). Reserved `RES0` bits (`[63:27]`, `[21:20]`, `[18:16]`, `[14]`,
    `[7:3]`) are RAZ/WI. -/
def fpcrMask : BitVec 32 := 0x07c89f00#32

/-- `FPCR.RMode` mask (`bits [23:22]`): rounding-mode control field (`00=RN`, `01=RP`, `10=RM`,
    `11=RZ`). -/
def fpcrRModeMask : BitVec 32 := 0x00c00000#32

/-- Modeled `DCZID_EL0` value for `DC ZVA` block granule `g`: `DZP = 0` (`DC ZVA` permitted),
    `BS = g.log2Words` (`4` for 64 bytes, `5` for 128 bytes). -/
def dczidVal (g : CacheLineSize) : BitVec 64 :=
  BitVec.ofNat 64 g.log2Words

/-- Modeled `CTR_EL0` value for minimum cache-line granule `c`: `RES1 = 1` (bit 31), `DIC = 0`
    (I-cache invalidation required), `IDC = 0` (D-cache clean to PoU required), `CWG = ERG =
    DminLine = IminLine = c.log2Words` (`4` for 64 bytes, `5` for 128 bytes), and `L1Ip = 3`
    (PIPT). -/
def ctrEl0ValOf (c : CacheLineSize) : BitVec 64 :=
  match c with
  | .b64  => 0x8444c004#64
  | .b128 => 0x8555c005#64

/-- Default 64-byte `CTR_EL0` value (`ctrEl0ValOf .b64 = 0x8444c004`). -/
def ctrEl0Val : BitVec 64 := ctrEl0ValOf .b64

/-- Per-byte AArch64 instruction-cache coherency stage (ARMv8-A §B2.4.4).
    Static ELF `.text` and initial states default to `.synced`. One-way W^X freezing
    (`mprotect(RW → RX)`) marks newly executable bytes `.dirty`; architectural cache maintenance
    advances them monotonically through
    `.dirty → .dcCleaned → .dsbAfterDc → .icInvalidated → .dsbAfterIc → .synced`. -/
inductive ICacheState where
  | dirty
  | dcCleaned
  | dsbAfterDc
  | icInvalidated
  | dsbAfterIc
  | synced
  deriving DecidableEq, Repr, Inhabited

namespace ICacheState

/-- Monotone stage rank (`0 = dirty .. 5 = synced`). -/
def rank : ICacheState → Nat
  | .dirty         => 0
  | .dcCleaned     => 1
  | .dsbAfterDc    => 2
  | .icInvalidated => 3
  | .dsbAfterIc    => 4
  | .synced        => 5

/-- Monotone `DC CVAU` transition on a cache line (`.dirty → .dcCleaned`). -/
def onDcCvau : ICacheState → ICacheState
  | .dirty => .dcCleaned
  | st     => st

/-- Monotone `IC IVAU` transition on a cache line (`.dsbAfterDc → .icInvalidated`). -/
def onIcIvau : ICacheState → ICacheState
  | .dsbAfterDc => .icInvalidated
  | st          => st

/-- Monotone `DSB ISH`/`OSH`/`SY` transition (`.dcCleaned → .dsbAfterDc`,
    `.icInvalidated → .dsbAfterIc`). -/
def onDsb : ICacheState → ICacheState
  | .dcCleaned     => .dsbAfterDc
  | .icInvalidated => .dsbAfterIc
  | st             => st

/-- Monotone `ISB` transition (`.dsbAfterIc → .synced`). -/
def onIsb : ICacheState → ICacheState
  | .dsbAfterIc => .synced
  | st          => st

end ICacheState

/-- Architectural AArch64 CPU state parameterized by an OS-specific extension record
    `OsExt` (defaulting to `Unit`) and per-byte virtual-memory metadata `VmExt` (defaulting to
    `Unit`).

    All fields except `os` are strictly architectural AArch64 user-space state:
    general-purpose registers (`regs`), SIMD/FP registers (`vregs`), `sp`, `pc`, `pstate`,
    `fpsr`, `tpidrEl0`, `dit`, finite LL/SC spurious-failure schedule (`exclFails`), byte-granular
    memory (`mem`), and execution status (`status`). -/
@[ext]
structure CpuState (OsExt : Type := Unit) (VmExt : Type := Unit) where
  regs      : RegFile := RegFile.empty
  vregs     : VRegFile := VRegFile.empty
  sp        : BitVec 64 := 0#64
  pc        : BitVec 64 := 0#64
  pstate    : PState := PState.zero
  mem       : Mem VmExt := Mem.empty
  tpidrEl0  : BitVec 64 := 0#64
  /-- Floating-point status register (`FPSR`), storing sticky IEEE 754 exception flags
      (`IOC`, `DZC`, `OFC`, `UFC`, `IXC`, `IDC`) and cumulative SIMD saturation (`QC`). -/
  fpsr      : BitVec 32 := 0#32
  /-- Floating-point control register (`FPCR`), masked to `fpcrMask` (`0x07c89f00`). Defaults to
      `0#32` (`RNE`, `FZ = 0`, `DN = 0`, `AHP = 0`, untrapped). Scalar FP honors `FPCR.RMode`
      (`bits [23:22]`); unmodeled non-zero control bits fail closed on FP execution rather than
      falsely trapping on `MSR FPCR`. -/
  fpcr      : BitVec 32 := 0#32
  /-- Architectural `TCR_EL1.TBI0` (Top-Byte-Ignore for EL0 user-half virtual addresses with
      bit `55 = 0`). Defaults to `false` (bare-metal reset); Linux EL0 `ElfImage.loadState`
      sets `tbi0 := true` matching `arch/arm64/mm/proc.S` (`TCR_EL1_TBI0`). -/
  tbi0      : Bool := false
  /-- Data Independent Timing control bit (`PSTATE.DIT`, `FEAT_DIT`), accessed via
      `MRS <Xt>, DIT` / `MSR DIT, <Xt>` (`bit 24` of `S3_3_C4_C2_5`) and `MSR DIT, #<imm4>`
      (`bit 0` of `CRm`). Reset to `false` on AArch64 reset (`PSR_MODE_EL0t`). -/
  dit       : Bool := false
  /-- Remaining schedule of spurious store-exclusive (`STXR*`/`STLXR*`/`STXP`/`STLXP`) failures.
      Every execution has finitely many spurious failures, adversarially placed: each
      non-faulting store-exclusive with a matching active `exclMon` consumes the head
      (`headD false`), failing (`Ws := 1`, memory unchanged) on `true` and succeeding (`Ws := 0`,
      performing the store) on `false` or once `exclFails` is empty. -/
  exclFails  : List Bool := []
  /-- Local exclusive reservation monitor set by `LDXR*`/`LDXP*` and cleared by `STXR*`/`STXP*`,
      `CLREX`, `SVC #0`, and same-thread stores. -/
  exclMon    : Option ExclMonitor := none
  /-- Fixed-before-execution architectural CPU hardware profile (cache/ZVA granules, `FPCR`
      `ImpDefBool` trap-enable support, optional ISA feature flags, and SVE vector length). -/
  cpu        : CpuProfile := CpuProfile.baseline
  /-- ARMv9 SVE / SVE2 architectural state (`vlLen`, upper `Z0..Z31`, `P0..P15`, `FFR`,
      `pendingMovprfx`). Defaults to 128-bit zeroed SVE state (`SveState.empty`). -/
  sve        : SveState := SveState.empty
  /-- Per-byte AArch64 instruction-cache coherency state (`ICacheState`), defaulting to `.synced`
      for static ELF `.text` and pure ISA tests. -/
  icache    : BitVec 64 → ICacheState := fun _ => .synced
  status    : ExecStatus := .Running
  /-- Operating-system-specific state extension (`Unit` for pure architectural ISA runs). -/
  os        : OsExt

instance {OsExt VmExt : Type} [Inhabited OsExt] : Inhabited (CpuState OsExt VmExt) :=
  ⟨{ os := default }⟩

namespace CpuState

/-- Hardware `DC ZVA` zero-block granule from `s.cpu`. -/
@[inline] def zvaGranule {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CacheLineSize :=
  s.cpu.zvaGranule

/-- Hardware minimum cache-line granule from `s.cpu`. -/
@[inline] def cacheLine {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CacheLineSize :=
  s.cpu.cacheLine

/-- Read a 128-bit SIMD/FP register (`V0..V31` / `Q0..Q31`). -/
def readVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 128 :=
  s.vregs.read idx

/-- Write a 128-bit SIMD/FP register (`V0..V31` / `Q0..Q31`). Per ARMv9 SVE architecture
    (`accessor_V_2`), writing a 128-bit or narrower `V` register zeros the upper SVE bits
    `Z[idx][VL-1:128]`. -/
def writeVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 128) :
    CpuState OsExt VmExt :=
  { s with
    vregs := s.vregs.write idx val
    sve   := s.sve.clearZHigh idx }

/-- Read a scalable vector register `Z[idx]` (`Z0..Z31`), combining the shared low 128 bits in
    `s.vregs` with the upper bits in `s.sve.zHigh`, masked to active `[VL-1:0]` bits. -/
def readZReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 2048 :=
  let lo : BitVec 2048 := (s.vregs.read idx).zeroExtend 2048
  let hi : BitVec 2048 := (s.sve.zHigh.read idx).zeroExtend 2048 <<< 128
  (hi ||| lo) &&& s.sve.zMask

/-- Write a scalable vector register `Z[idx]` (`Z0..Z31`), masking to active `[VL-1:0]` bits,
    storing `[127:0]` in `s.vregs` and `[2047:128]` in `s.sve.zHigh`. -/
def writeZReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 2048) :
    CpuState OsExt VmExt :=
  let masked := val &&& s.sve.zMask
  { s with
    vregs := s.vregs.write idx (masked.truncate 128)
    sve   := { s.sve with zHigh := s.sve.zHigh.write idx ((masked >>> 128).truncate 1920) } }

/-- Read predicate register `P[idx]` (`P0..P15`), masked to active `[PL-1:0]` bits. -/
def readPReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 4) : BitVec 256 :=
  s.sve.readPReg idx

/-- Write predicate register `P[idx]` (`P0..P15`), zeroing bits `[255:PL]`. -/
def writePReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 4) (val : BitVec 256) :
    CpuState OsExt VmExt :=
  { s with sve := s.sve.writePReg idx val }

/-- Read First-Fault Register `FFR`, masked to active `[PL-1:0]` bits. -/
def readFfr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : BitVec 256 :=
  s.sve.readFfr

/-- Write First-Fault Register `FFR`, zeroing bits `[255:PL]`. -/
def writeFfr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (val : BitVec 256) :
    CpuState OsExt VmExt :=
  { s with sve := s.sve.writeFfr val }

/-- Set the entire SVE state record. -/
def setSve {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (sve : SveState) :
    CpuState OsExt VmExt :=
  { s with sve := sve }

/-- Read the low 64 bits (`D0..D31`) of SIMD/FP register `idx`. -/
def readVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 64 :=
  (s.readVReg128 idx).truncate 64

/-- Write a 64-bit value (`D0..D31` or 64-bit vector `v.8b`/`v.4h`/`v.2s`/`v.1d`), zero-extending to 128 bits per AArch64 architecture. -/
def writeVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 64) :
    CpuState OsExt VmExt :=
  s.writeVReg128 idx (val.zeroExtend 128)

/-- Read the low 32 bits (`S0..S31`) of SIMD/FP register `idx`. -/
def readVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 32 :=
  (s.readVReg128 idx).truncate 32

/-- Write a 32-bit value (`S0..S31`), zero-extending to 128 bits per AArch64 architecture. -/
def writeVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 32) :
    CpuState OsExt VmExt :=
  s.writeVReg128 idx (val.zeroExtend 128)

/-- Read the low 16 bits (`H0..H31`) of SIMD/FP register `idx`. -/
def readVReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 16 :=
  (s.readVReg128 idx).truncate 16

/-- Write a 16-bit value (`H0..H31`), zero-extending to 128 bits per AArch64 architecture. -/
def writeVReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 16) :
    CpuState OsExt VmExt :=
  s.writeVReg128 idx (val.zeroExtend 128)

/-- Read a 64-bit register (`X0..X30`, `SP`, or `XZR`). -/
def readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) : BitVec 64 :=
  match r with
  | .gpr idx => if idx == 31#5 then 0#64 else s.regs.read idx
  | .sp      => s.sp
  | .xzr     => 0#64

/-- Write a 64-bit register (`X0..X30`, `SP`, or `XZR`). Writes to `XZR` are ignored. -/
def writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (val : BitVec 64) :
    CpuState OsExt VmExt :=
  { s with
    regs := match r with
      | .gpr idx => if idx == 31#5 then s.regs else s.regs.write idx val
      | _ => s.regs
    sp := match r with
      | .sp => val
      | _ => s.sp }

/-- Read the low 32 bits of a register (`W0..W30`, `WSP`, or `WZR`). -/
def readReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) : BitVec 32 :=
  (s.readReg64 r).truncate 32

/-- Write a 32-bit value to a register (`W0..W30`, `WSP`, or `WZR`), zero-extending to 64 bits per AArch64 architecture. -/
def writeReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (val : BitVec 32) :
    CpuState OsExt VmExt :=
  s.writeReg64 r (val.zeroExtend 64)

/-- Read register at width `w` (`W32` zero-extended to 64 bits, or `W64`). -/
def readReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : Width) (r : Reg) : BitVec 64 :=
  match w with
  | .W32 => (s.readReg32 r).zeroExtend 64
  | .W64 => s.readReg64 r

/-- Write register at width `w` (`W32` truncates to 32 bits and zero-extends to 64 bits; `W64` writes all 64 bits). -/
def writeReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : Width) (r : Reg) (val : BitVec 64) :
    CpuState OsExt VmExt :=
  s.writeReg64 r (match w with | .W32 => (val.truncate 32).zeroExtend 64 | .W64 => val)

/-- Advance `PC` by 4 bytes (`s.pc + 4`). -/
def advancePC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with pc := s.pc + 4#64 }

/-- Set `PC` to `newPC`. -/
def setPC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (newPC : BitVec 64) : CpuState OsExt VmExt :=
  { s with pc := newPC }

/-- Update `PState` flags. -/
def setPState {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : CpuState OsExt VmExt :=
  { s with pstate := ps }

/-- Set `FPSR` to `fpsr`. -/
def setFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (fpsr : BitVec 32) : CpuState OsExt VmExt :=
  { s with fpsr := fpsr }

/-- Accumulate exception or saturation flags into `FPSR` (`s.fpsr ||| flags`). -/
def orFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (flags : BitVec 32) : CpuState OsExt VmExt :=
  { s with fpsr := s.fpsr ||| flags }

/-- Set `FPCR` to `fpcr`. -/
def setFpcr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (fpcr : BitVec 32) : CpuState OsExt VmExt :=
  { s with fpcr := fpcr }

/-- Translate an EL0 data virtual address under `TCR_EL1.TBI0`: when `s.tbi0 = true` and
    bit `55` is `0` (user half), bits `[63:56]` are cleared per ARM ASL `EffectiveTBI` /
    `AddrTop` and Linux `untagged_addr(addr)` (`arch/arm64/include/asm/memory.h:287-294`).
    When `s.tbi0 = false` or bit `55` is `1`, returns `addr` unchanged. -/
@[inline] def untagDataAddr {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (addr : BitVec 64) : BitVec 64 :=
  if s.tbi0 && !addr.getLsbD 55 then addr &&& 0x00ffffffffffffff#64 else addr

/-- Set `PSTATE.DIT` (`dit`). -/
def setDit {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (dit : Bool) : CpuState OsExt VmExt :=
  { s with dit := dit }

/-- Update memory without modifying the local exclusive monitor. -/
def setMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : CpuState OsExt VmExt :=
  { s with mem := m }

/-- Update memory for a user-space store instruction, clearing the local exclusive monitor per
    ARM ARM B2.9.2. -/
def storeMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : CpuState OsExt VmExt :=
  { s with mem := m, exclMon := none }

/-- Set the local exclusive reservation monitor. -/
def setExclMon {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (mon : Option ExclMonitor) :
    CpuState OsExt VmExt :=
  { s with exclMon := mon }

/-- Clear the local exclusive reservation monitor. -/
def clearExclMon {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with exclMon := none }

/-- Update execution status. -/
def setStatus {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (st : ExecStatus) : CpuState OsExt VmExt :=
  { s with status := st }

/-- Update the OS extension record. -/
def setOs {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (os : OsExt) : CpuState OsExt VmExt :=
  { s with os := os }

/-- Update the per-byte instruction-cache coherency map. -/
def setIcache {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ic : BitVec 64 → ICacheState) :
    CpuState OsExt VmExt :=
  { s with icache := ic }

/-- True iff every byte in `[addr, addr + n)` (wrapping modulo `2^64`) has `icache = .synced`. -/
def allIcacheSynced {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (addr : BitVec 64) :
    Nat → Bool
  | 0 => true
  | n + 1 => (s.icache addr == .synced) && s.allIcacheSynced (addr + 1#64) n

/-- Mark `[base, base + len)` as `.dirty` in `s.icache` (used on AArch64 one-way W^X
    `mprotect(RW → RX)` freeze). -/
def dirtyIcacheRange {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (base : BitVec 64)
    (len : Nat) : CpuState OsExt VmExt :=
  { s with icache := fun a => if (a - base).toNat < len then .dirty else s.icache a }

/-- Apply `DC CVAU` to the `s.cacheLine.bytes`-byte cache line `[ea, ea + s.cacheLine.bytes)`. -/
def dcCvauLine {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ea : BitVec 64) :
    CpuState OsExt VmExt :=
  let n := s.cacheLine.bytes
  { s with icache := fun a => if (a - ea).toNat < n then (s.icache a).onDcCvau else s.icache a }

/-- Apply `IC IVAU` to the `s.cacheLine.bytes`-byte cache line `[ea, ea + s.cacheLine.bytes)`. -/
def icIvauLine {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ea : BitVec 64) :
    CpuState OsExt VmExt :=
  let n := s.cacheLine.bytes
  { s with icache := fun a => if (a - ea).toNat < n then (s.icache a).onIcIvau else s.icache a }

/-- Apply `DSB ISH`/`OSH`/`SY` globally to `s.icache`. -/
def dsbIcache {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with icache := fun a => (s.icache a).onDsb }

/-- Apply `ISB` globally to `s.icache`. -/
def isbIcache {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with icache := fun a => (s.icache a).onIsb }

/-- Whether the next non-faulting store-exclusive (`STXR*`/`STLXR*`/`STXP`/`STLXP`) will
    spuriously fail (`s.exclFails.headD false`). Once the finite list `s.exclFails` is
    exhausted, store-exclusives succeed (`false`). -/
def exclWillFail {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : Bool :=
  s.exclFails.headD false

/-- Consume one store-exclusive failure decision (`s.exclFails.tail`). -/
def stepExclOracle {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with exclFails := s.exclFails.tail }

/-- Architectural stack pointer alignment predicate (`CheckSPAlignment()` in ARMv8-A pseudocode):
    whenever `SP` is used as the base register of a memory access, `SP` must be 16-byte aligned
    (`SP[3:0] == 0b0000`).

    Structured ASL: `arm-asl-extract query CheckSPAlignment` (`shared_pseudocode.xml`, see
    `.agents/skills/review-arm64-asl/SKILL.md`).

    See the ARM Architecture Reference Manual (DDI 0487):
    - [Section D1.4.10: Program Counter and stack pointer alignment](https://developer.arm.com/documentation/ddi0487/latest/%2DPart-D-The-AArch64-System-Level-Architecture/%2DChapter-D1-The-AArch64-System-Level-Programmers--Model/%2DD1-4-Exceptions/%2DD1-4-10-Program-Counter-and-stack-pointer-alignment)
    - [Section C6.1.3: Use of the stack pointer](https://developer.arm.com/documentation/ddi0487/latest/%2DPart-C-The-AArch64-Instruction-Set/%2DChapter-C6-A64-Base-Instruction-Descriptions/%2DC6-1-About-the-A64-base-instructions/%2DC6-1-3-Use-of-the-stack-pointer)
    - [Section J1.2.305: `CheckSPAlignment` pseudocode](https://developer.arm.com/documentation/ddi0487/latest/%2DPart-J-Architectural-Pseudocode/%2DChapter-J1-A-profile-Architecture-Pseudocode/%2DJ1-2-Pseudocode-for-AArch64-operation/%2DJ1-2-305-CheckSPAlignment) -/
@[inline] def spAligned {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : Bool :=
  (s.sp &&& 0b1111#64) == 0#64

end CpuState

end Arm64
