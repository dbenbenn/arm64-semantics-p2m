/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/Loader.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
Also removed the second import `public meta import Arm64.Trusted.Process.Types`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Elf64
public import Definitions.Def_Arm64v101_Process_Types
public import Definitions.Def_Arm64v101_Pure_Align
public import Definitions.Def_Arm64v101_Pure_Bytes

/-!
# Static ELF64 Loader & Linux AArch64 Initial Process State (`Arm64.Trusted.Process.Loader`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Instantiates `AsmCore.Process.Elf64` for Linux AArch64 (`arm64ElfCfg`:
  `EM_AARCH64 = 183`, `vaLimit = 2 ^ 48`, 4-byte entry alignment, `"aarch64\0"` platform string,
  `PT_ARM_EXIDX` acceptance), re-exports ELF64 parser and initial-stack helpers, and defines the
  AArch64 process state loader (`ElfImage.loadState`, `loadElf`).
-/

@[expose] public section

namespace Arm64.Process

export AsmCore.Process (
  ElfArchConfig insertRegionSorted
  regionAlignedValidFor regionsDisjointAndAlignedFor entryInExecRegionFor
  parseProgramHeaderFor parseProgramHeadersFor
  readStrtabCString parseSymtabEntries findSymtabShdr filterUnambiguousSymbols parseSymtab
  packCStringList INITIAL_STACK_EXPAND stackInfoPadding initialMappedStackBytes
  buildInitialStackFor initFsState
)

/-- Linux AArch64 ELF64 configuration (`EM_AARCH64 = 183`, 48-bit user VA space, 4-byte aligned
    fixed-width entry instruction, `"aarch64\0"` `AT_PLATFORM`, `PT_ARM_EXIDX` accepted). -/
def arm64ElfCfg : ElfArchConfig where
  eMachine       := 183#16
  vaLimit        := BitVec.ofNat 64 (2 ^ 48)
  entryAlign     := 4
  entryMinBytes  := 4
  platformBytes  := [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8]
  acceptArmExidx := true

/-- Check that a single region is page-aligned, non-empty, within 48-bit user address space,
    mapped, and W^X compliant. -/
abbrev regionAlignedValid (r : Snapshot.Region) : Bool :=
  regionAlignedValidFor arm64ElfCfg r

/-- Check that adjacent regions in a sorted list are strictly non-overlapping and page-aligned. -/
abbrev regionsDisjointAndAligned (rs : List Snapshot.Region) : Bool :=
  regionsDisjointAndAlignedFor arm64ElfCfg rs

/-- Check that `entry` is 4-byte aligned and lies within an executable (`perm.x`) region. -/
abbrev entryInExecRegion (entry : BitVec 64) (regions : List Snapshot.Region) : Bool :=
  entryInExecRegionFor arm64ElfCfg entry regions

/-- Parse a single 56-byte AArch64 ELF64 program header. -/
abbrev parseProgramHeader (bytes : List (BitVec 8)) (fileSize : Nat) (ph : List (BitVec 8))
    (ePhoff ePhBytes : Nat) (accRegions : List Snapshot.Region) (accPhdrVaddr : BitVec 64)
    (accMaxEnd : Nat) : Except String (List Snapshot.Region × BitVec 64 × Nat) :=
  parseProgramHeaderFor arm64ElfCfg bytes fileSize ph ePhoff ePhBytes accRegions accPhdrVaddr accMaxEnd

/-- Parse `ePhnum` 56-byte AArch64 ELF64 program headers from `phTable`. -/
abbrev parseProgramHeaders (bytes : List (BitVec 8)) (fileSize ePhoff ePhBytes : Nat)
    (n : Nat) (phTable : List (BitVec 8)) (regs : List Snapshot.Region) (phdr : BitVec 64)
    (mx : Nat) : Except String (List Snapshot.Region × BitVec 64 × Nat) :=
  parseProgramHeadersFor arm64ElfCfg bytes fileSize ePhoff ePhBytes n phTable regs phdr mx

/-- Construct the initial Linux AArch64 user stack frame (`[sp, stackTop)`) for `img` and `inputs`. -/
abbrev buildInitialStack (img : ElfImage) (inputs : ProcessInputs) :
    Except String (BitVec 64 × Snapshot.Region) :=
  buildInitialStackFor arm64ElfCfg img inputs

end Arm64.Process

namespace AsmCore.Process.ElfImage

open Arm64 Arm64.Process

/-- Structural well-formedness check on a parsed AArch64 `ElfImage`. -/
abbrev WellFormed (img : ElfImage) : Bool :=
  img.WellFormedFor arm64ElfCfg

/-- Parse a raw ELF64 `ET_EXEC` AArch64 binary (`List (BitVec 8)`) into an `ElfImage`. -/
abbrev parse (bytes : List (BitVec 8)) : Except String ElfImage :=
  ElfImage.parseFor arm64ElfCfg bytes

/-- Load a validated AArch64 `ElfImage` with `inputs` into its initial `Arm64.State`:
    - Rejects any `inputs.dirs` or `inputs.files` path with a leading `'/'` or `".."` segment, or
      any initial regular file exceeding `MAX_LFS_FILESIZE` (`2 ^ 63 - 1`), fail-closed.
    - Maps all `PT_LOAD` segments and the populated stack frame `[sp, stackTop)` via
      `Snapshot.loadCellAt`, and zero-maps `[stackTop - stackSize, sp)` via `Mem.mapZero`.
    - Sets `pc = img.entry`, `sp` to the 16-byte-aligned initial stack pointer, zeroes `regs` and
      `vregs`, installs `cpu` and configures `sve` at vector length `cpu.sveVl`, and populates
      `brkStart`, `brk`, `physMemAvail`, `fs`, `exclFails`, `sigMask`, and `sigPending`. -/
def loadState (img : ElfImage) (inputs : ProcessInputs := {})
    (cpu : CpuProfile := .baseline) : Except String Arm64.State := do
  if !img.WellFormed then
    .error "ElfImage.loadState: image is not WellFormed"
  if inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) then
    .error "ElfImage.loadState: inputs.dirs paths must be relative without '..'"
  if inputs.files.any (fun (p, bs) => hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) then
    .error "ElfImage.loadState: inputs.files paths must be relative without '..' and size <= MAX_LFS_FILESIZE"
  let (sp, stackRegion) ← buildInitialStack img inputs
  let ptLoadBytes := img.segments.foldl (fun acc r => acc + r.bytes.length) 0
  let ptLoadDataBytes := img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0
  let initStackMapped := initialMappedStackBytes inputs sp.toNat
  let initTotalVm := ptLoadBytes + initStackMapped
  let rlimAsExceeds : Bool := match inputs.init.rlimits.rlimAs with
    | some lim => decide (initTotalVm > (lim / Obj.pageSize) * Obj.pageSize)
    | none => false
  if rlimAsExceeds then
    .error "ElfImage.loadState: initial virtual mappings exceed RLIMIT_AS"
  let rlimDataExceeds : Bool := match inputs.init.rlimits.rlimData with
    | some lim => decide (ptLoadDataBytes > (lim / Obj.pageSize) * Obj.pageSize)
    | none => false
  if rlimDataExceeds then
    .error "ElfImage.loadState: initial data mappings exceed RLIMIT_DATA"
  let mappedStackSize :=
    if inputs.init.rlimits.rlimAs.isSome then initStackMapped else inputs.init.stackSize
  let stackLo := inputs.init.stackTop.toNat - mappedStackSize
  let initStackFloor := inputs.init.stackTop.toNat - initStackMapped
  let stackBase := BitVec.ofNat 64 stackLo
  let baseMem : Memory := ⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
  let mem := baseMem.mapZero stackBase mappedStackSize
  pure {
    regs         := RegFile.empty
    vregs        := VRegFile.empty
    sp           := sp
    pc           := img.entry
    pstate       := PState.zero
    mem          := mem
    tpidrEl0     := 0#64
    fpcr         := 0#32
    tbi0         := true
    exclFails    := inputs.init.exclFails
    exclMon      := none
    cpu          := cpu
    sve          := SveState.ofVlLen cpu.sveVl.toVlLen
    status       := .Running
    os           := {
      brkStart     := img.brkStart
      brk          := img.brkStart
      physMemAvail := inputs.init.physMemAvail
      rlimits      := inputs.init.rlimits
      totalVm      := initTotalVm
      dataVm       := ptLoadDataBytes
      dataSegBytes := ptLoadDataBytes
      isStackByte    := fun a => decide (stackLo ≤ a.toNat ∧ a.toNat < inputs.init.stackTop.toNat)
      initStackFloor := initStackFloor
      fs           := initFsState inputs
      trace        := []
      sigMask      := inputs.init.initSigMask &&& ~~~0x40100#64
      sigPending   := 0#64
    } }

end AsmCore.Process.ElfImage

namespace Arm64.Process

namespace ElfImage
export AsmCore.Process.ElfImage (WellFormedFor parseFor WellFormed parse loadState)
end ElfImage

/-- Parse raw ELF64 `ET_EXEC` bytes (`List (BitVec 8)`) and load the initial process `State`. -/
def loadElf (elfBytes : List (BitVec 8)) (inputs : ProcessInputs := {})
    (cpu : CpuProfile := .baseline) : Except String State := do
  let img ← ElfImage.parse elfBytes
  img.loadState inputs cpu

end Arm64.Process
