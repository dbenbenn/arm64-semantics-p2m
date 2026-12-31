/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/Elf64.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
Also removed the second import `public meta import AsmCore.Process.Types`.
Also 7 interpolated strings written out as their elaboration `toString … ++ …`, because prove2.me rejects interpolated strings.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Types

/-!
# Architecture-Parameterized Static ELF64 Loader (`AsmCore.Process.Elf64`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Architecture ELF configuration (`ElfArchConfig`), pure-Lean static
  ELF64 `ET_EXEC` parser (`ElfImage.parseFor`, including `SHT_SYMTAB`/`SHT_STRTAB` function symbol
  extraction), well-formedness check (`ElfImage.WellFormedFor`), deterministic Linux initial
  stack/auxiliary-vector builder (`buildInitialStackFor`), and initial file-descriptor and
  working-directory file-system setup (`initFsState`).
-/

@[expose] public section

namespace AsmCore.Process

/-- Architecture-specific ELF64 and initial-stack parameters:
    - `eMachine`: expected ELF `e_machine` code (e.g. `183` for `EM_AARCH64`),
    - `vaLimit`: user virtual-address space ceiling for `PT_LOAD` segments,
    - `entryAlign`: required entry-point alignment in bytes (`4` for fixed-width 32-bit ISAs, `1`
      for byte-aligned variable-length ISAs),
    - `entryMinBytes`: minimum executable bytes required at `e_entry`,
    - `platformBytes`: NUL-terminated `AT_PLATFORM` string bytes (e.g. `"aarch64\0"`),
    - `acceptArmExidx`: whether to accept ARM-specific program header type `0x70000002`. -/
structure ElfArchConfig where
  eMachine       : BitVec 16
  vaLimit        : BitVec 64
  entryAlign     : Nat
  entryMinBytes  : Nat
  platformBytes  : List (BitVec 8)
  acceptArmExidx : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## Pure-Lean ELF64 `ET_EXEC` Parser (`ElfImage.parseFor`) -/

/-- Insert a `Snapshot.Region` into a list ordered by ascending `start.toNat`. -/
def insertRegionSorted (r : Snapshot.Region) : List Snapshot.Region → List Snapshot.Region
  | [] => [r]
  | q :: qs =>
    if r.start.toNat ≤ q.start.toNat then r :: q :: qs
    else q :: insertRegionSorted r qs

/-- Check that a single region is page-aligned, non-empty, within `cfg.vaLimit`, mapped, and W^X
    compliant. -/
def regionAlignedValidFor (cfg : ElfArchConfig) (r : Snapshot.Region) : Bool :=
  let len := r.bytes.length
  r.start.toNat ≥ Obj.pageSize &&
  r.start.toNat % Obj.pageSize == 0 &&
  len > 0 &&
  len % Obj.pageSize == 0 &&
  r.start.toNat + len ≤ cfg.vaLimit.toNat &&
  !(r.perm.w && r.perm.x) &&
  (r.perm.r || r.perm.w || r.perm.x)

/-- Check that adjacent regions in a sorted list are strictly non-overlapping and page-aligned. -/
def regionsDisjointAndAlignedFor (cfg : ElfArchConfig) : List Snapshot.Region → Bool
  | [] => true
  | [r] => regionAlignedValidFor cfg r
  | r1 :: r2 :: rest =>
    regionAlignedValidFor cfg r1 &&
    r1.start.toNat + r1.bytes.length ≤ r2.start.toNat &&
    regionsDisjointAndAlignedFor cfg (r2 :: rest)

/-- Check that `entry` satisfies `cfg.entryAlign` and lies within an executable (`perm.x`) region
    with at least `cfg.entryMinBytes` bytes remaining. -/
def entryInExecRegionFor (cfg : ElfArchConfig) (entry : BitVec 64)
    (regions : List Snapshot.Region) : Bool :=
  (cfg.entryAlign == 0 || entry.toNat % cfg.entryAlign == 0) &&
  regions.any fun r =>
    r.perm.x &&
    r.start.toNat ≤ entry.toNat &&
    entry.toNat + cfg.entryMinBytes ≤ r.start.toNat + r.bytes.length

/-- Structural well-formedness check on a parsed `ElfImage` under `cfg : ElfArchConfig`. -/
def ElfImage.WellFormedFor (cfg : ElfArchConfig) (img : ElfImage) : Bool :=
  !img.segments.isEmpty &&
  img.phent == 56 &&
  regionsDisjointAndAlignedFor cfg img.segments &&
  entryInExecRegionFor cfg img.entry img.segments &&
  img.brkStart.toNat % Obj.pageSize == 0 &&
  img.segments.all (fun r => r.start.toNat + r.bytes.length ≤ img.brkStart.toNat)

/-- Parse a single 56-byte ELF64 program header `ph` over `bytes : List (BitVec 8)` of length `fileSize`.
    Fails closed on `PT_INTERP`, `PT_DYNAMIC`, executable `PT_GNU_STACK`, W+X segments, or unknown
    segment types. -/
def parseProgramHeaderFor (cfg : ElfArchConfig) (bytes : List (BitVec 8)) (fileSize : Nat)
    (ph : List (BitVec 8)) (ePhoff ePhBytes : Nat) (accRegions : List Snapshot.Region)
    (accPhdrVaddr : BitVec 64) (accMaxEnd : Nat) :
    Except String (List Snapshot.Region × BitVec 64 × Nat) := do
  let pType   := listReadU32LE ph 0
  let pFlags  := listReadU32LE ph 4
  let pOffset := listReadU64LE ph 8
  let pVaddr  := listReadU64LE ph 16
  let pFilesz := listReadU64LE ph 32
  let pMemsz  := listReadU64LE ph 40
  if pType == 0 then
    pure (accRegions, accPhdrVaddr, accMaxEnd)
  else if pType == 2 then
    .error "ElfImage.parse: dynamic ELF (PT_DYNAMIC) is not supported"
  else if pType == 3 then
    .error "ElfImage.parse: dynamic interpreter (PT_INTERP) is not supported"
  else if pType == 6 then
    pure (accRegions, BitVec.ofNat 64 pVaddr, accMaxEnd)
  else if pType == 0x6474e551 then
    if (pFlags &&& 1) != 0 then
      .error "ElfImage.parse: executable stack (PT_GNU_STACK with PF_X) is not supported"
    else
      pure (accRegions, accPhdrVaddr, accMaxEnd)
  else if pType == 4 || pType == 7 || pType == 0x6474e550 || pType == 0x6474e552 ||
          pType == 0x6474e553 || (cfg.acceptArmExidx && pType == 0x70000002) then
    pure (accRegions, accPhdrVaddr, accMaxEnd)
  else if pType == 1 then
    if pMemsz == 0 then
      .error "ElfImage.parse: zero-size PT_LOAD segment is not supported"
    else
      if pOffset + pFilesz > fileSize then
        .error "ElfImage.parse: PT_LOAD segment exceeds file size"
      if pFilesz > pMemsz then
        .error "ElfImage.parse: PT_LOAD p_filesz exceeds p_memsz"
      if pVaddr < Obj.pageSize then
        .error "ElfImage.parse: PT_LOAD maps below first page (0x1000)"
      if pVaddr % Obj.pageSize != pOffset % Obj.pageSize then
        .error "ElfImage.parse: PT_LOAD p_vaddr and p_offset are not page-congruent"
      let perm : Perm :=
        { r := (pFlags &&& 4) != 0
          w := (pFlags &&& 2) != 0
          x := (pFlags &&& 1) != 0 }
      if perm.w && perm.x then
        .error "ElfImage.parse: W+X PT_LOAD segment is not supported"
      if !(perm.r || perm.w || perm.x) then
        .error "ElfImage.parse: PT_LOAD segment has no permissions"
      if pFilesz < pMemsz && !perm.w then
        .error "ElfImage.parse: non-writable PT_LOAD segment has p_filesz < p_memsz"
      let pageStart := pageAlignDown pVaddr
      let lead      := pVaddr - pageStart
      let pageEnd   := pageAlignUp (pVaddr + pMemsz)
      if pageEnd > cfg.vaLimit.toNat then
        .error "ElfImage.parse: PT_LOAD segment exceeds user address space"
      let regionSize := pageEnd - pageStart
      let regBytes : List (BitVec 8) :=
        if pFilesz == pMemsz then
          let fileStart := pOffset - lead
          let avail     := Nat.min regionSize (fileSize - fileStart)
          let fileBytes := (bytes.drop fileStart).take avail
          let padLen    := regionSize - avail
          if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
        else if pFilesz > 0 then
          let fileStart := pOffset - lead
          let fileLen   := (pOffset + pFilesz) - fileStart
          let fileBytes := (bytes.drop fileStart).take fileLen
          let tailLen   := pageEnd - (pVaddr + pFilesz)
          if tailLen == 0 then fileBytes else fileBytes ++ List.replicate tailLen 0#8
        else
          List.replicate regionSize 0#8
      let nonAnonLen := if pFilesz > 0 then pageAlignUp (pVaddr + pFilesz) - pageStart else 0
      let reg : Snapshot.Region :=
        { start      := BitVec.ofNat 64 pageStart
          perm       := perm
          bytes      := regBytes
          nonAnonLen := nonAnonLen }
      let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
      let fileMapEnd   := pOffset + pFilesz
      let phdrVaddr' :=
        if accPhdrVaddr != 0#64 then accPhdrVaddr
        else if fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
          BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
            (if fileMapStart == pOffset then lead else 0))
        else 0#64
      pure (insertRegionSorted reg accRegions, phdrVaddr', Nat.max accMaxEnd pageEnd)
  else
    .error (toString "ElfImage.parse: unsupported program header type " ++ toString (pType) : String)

/-- Parse `ePhnum` 56-byte program headers from `phTable`. -/
def parseProgramHeadersFor (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (fileSize ePhoff ePhBytes : Nat) :
    Nat → List (BitVec 8) → List Snapshot.Region → BitVec 64 → Nat →
    Except String (List Snapshot.Region × BitVec 64 × Nat)
  | 0, _, regs, phdr, mx => pure (regs, phdr, mx)
  | n + 1, phTable, regs, phdr, mx => do
    let (regs', phdr', mx') ←
      parseProgramHeaderFor cfg bytes fileSize phTable ePhoff ePhBytes regs phdr mx
    parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n (phTable.drop 56) regs' phdr' mx'

/-- Read a NUL-terminated string from `bs` within `rem` remaining bytes of `.strtab`. -/
def readStrtabCString : Nat → List (BitVec 8) → List Char → Option String
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | rem + 1, b :: bs, acc =>
    if b == 0#8 then
      some (String.ofList acc.reverse)
    else
      readStrtabCString rem bs (Char.ofNat b.toNat :: acc)

/-- Walk `numEntries` 24-byte ELF64 `SHT_SYMTAB` entries by structural recursion on `numEntries`,
    extracting defined `STT_FUNC` (`(st_info &&& 0xf) == 2`, `st_shndx != 0`, `st_name != 0`)
    symbols `(name, vaddr)`. -/
def parseSymtabEntries (strtab : List (BitVec 8)) (strSize : Nat) :
    Nat → List (BitVec 8) → List (String × BitVec 64) →
    Except String (List (String × BitVec 64))
  | 0, _, acc => .ok acc.reverse
  | n + 1, sym, acc =>
    let nextSym := sym.drop 24
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      let stName := listReadU32LE sym 0
      if stName == 0 then
        parseSymtabEntries strtab strSize n nextSym acc
      else if stName ≥ strSize then
        .error "ElfImage.parse: symbol st_name out of bounds in .strtab"
      else
        match readStrtabCString (strSize - stName) (strtab.drop stName) [] with
        | none => .error "ElfImage.parse: unterminated symbol name in .strtab"
        | some name =>
          let stValue := listReadU64LE sym 8
          parseSymtabEntries strtab strSize n nextSym
            ((name, BitVec.ofNat 64 stValue) :: acc)
    else
      parseSymtabEntries strtab strSize n nextSym acc

/-- Scan `eShnum` 64-byte section headers in `shTable` for `SHT_SYMTAB` (`sh_type == 2`),
    returning `some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize)`. -/
def findSymtabShdr : Nat → List (BitVec 8) → Option (Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _ => none
  | n + 1, sh =>
    if listReadU32LE sh 4 == 2 then
      some (listReadU64LE sh 8, listReadU64LE sh 24, listReadU64LE sh 32,
            listReadU32LE sh 40, listReadU32LE sh 44, listReadU64LE sh 56)
    else
      findSymtabShdr n (sh.drop 64)

/-- Keep only entries in `syms` whose name maps to a single address across `syms`, dropping any
    symbol name that occurs at two or more distinct addresses. -/
def filterUnambiguousSymbols (syms : List (String × BitVec 64)) : List (String × BitVec 64) :=
  syms.filter fun p => syms.all fun q => q.1 != p.1 || q.2 == p.2

/-- Extract defined `STT_FUNC` symbols from `SHT_SYMTAB` / `SHT_STRTAB` in `bytes : List (BitVec 8)`.
    Global and weak symbols (`sh_info .. totalEntries - 1`) appear before unambiguous local
    symbols (`0 .. sh_info - 1`) so global definitions take precedence while unique `STB_LOCAL`
    functions (e.g. `-fvisibility=hidden` C or internal Rust symbols) remain resolvable. Any
    `STB_LOCAL` name that occurs at two or more distinct addresses is omitted so lookup fails
    closed when no global definition exists. -/
def parseSymtab (bytes : List (BitVec 8)) (fileSize eShoff eShentsize eShnum : Nat) :
    Except String (List (String × BitVec 64)) := do
  if eShoff == 0 then
    pure []
  else if eShnum == 0 then
    .error "ElfImage.parse: extended e_shnum (e_shnum=0 with e_shoff!=0) is not supported"
  else
    if eShentsize != 64 then
      .error (toString "ElfImage.parse: expected e_shentsize=64, got " ++ toString (eShentsize) : String)
    let eShBytes := eShnum * 64
    if eShoff + eShBytes > fileSize then
      .error "ElfImage.parse: section header table exceeds file size"
    let shTable := bytes.drop eShoff
    match findSymtabShdr eShnum shTable with
    | none => pure []
    | some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize) =>
      if (shFlags &&& 0x800) != 0 then
        .error "ElfImage.parse: compressed SHT_SYMTAB (SHF_COMPRESSED) is not supported"
      if shEntsize != 24 then
        .error (toString "ElfImage.parse: expected SHT_SYMTAB sh_entsize=24, got " ++ toString (shEntsize) : String)
      if shOffset + shSize > fileSize then
        .error "ElfImage.parse: SHT_SYMTAB section exceeds file size"
      if shSize % 24 != 0 then
        .error "ElfImage.parse: SHT_SYMTAB sh_size is not a multiple of 24"
      let totalEntries := shSize / 24
      if shInfo > totalEntries then
        .error "ElfImage.parse: SHT_SYMTAB sh_info exceeds symbol count"
      if shLink ≥ eShnum then
        .error "ElfImage.parse: SHT_SYMTAB sh_link out of bounds"
      let strSh     := shTable.drop (shLink * 64)
      let strType   := listReadU32LE strSh 4
      let strFlags  := listReadU64LE strSh 8
      let strOffset := listReadU64LE strSh 24
      let strSize   := listReadU64LE strSh 32
      if strType != 3 then
        .error "ElfImage.parse: SHT_SYMTAB sh_link is not SHT_STRTAB (3)"
      if (strFlags &&& 0x800) != 0 then
        .error "ElfImage.parse: compressed SHT_STRTAB (SHF_COMPRESSED) is not supported"
      if strOffset + strSize > fileSize then
        .error "ElfImage.parse: SHT_STRTAB section exceeds file size"
      let globalStart := shOffset + shInfo * 24
      let strtab      := bytes.drop strOffset
      let globalSyms  ← parseSymtabEntries strtab strSize (totalEntries - shInfo) (bytes.drop globalStart) []
      let localSyms   ← parseSymtabEntries strtab strSize shInfo (bytes.drop shOffset) []
      pure (globalSyms ++ filterUnambiguousSymbols localSyms)

/-- Parse a raw ELF64 `ET_EXEC` binary (`List (BitVec 8)`) into an `ElfImage` under `cfg`.
    Reference: System V ABI (ELF-64 Object File Format). -/
def ElfImage.parseFor (cfg : ElfArchConfig) (bytes : List (BitVec 8)) : Except String ElfImage := do
  let fileSize := bytes.length
  if fileSize < 64 then
    .error "ElfImage.parse: file shorter than 64-byte ELF64 header"
  if listGetByte bytes 0 != 0x7f || listGetByte bytes 1 != 0x45 ||
     listGetByte bytes 2 != 0x4c || listGetByte bytes 3 != 0x46 then
    .error "ElfImage.parse: bad ELF magic"
  if listGetByte bytes 4 != 2 then
    .error "ElfImage.parse: expected ELFCLASS64 (2)"
  if listGetByte bytes 5 != 1 then
    .error "ElfImage.parse: expected ELFDATA2LSB (1, little-endian)"
  if listGetByte bytes 6 != 1 then
    .error "ElfImage.parse: expected EV_CURRENT (1)"
  let eType      := listReadU16LE bytes 16
  let eMachine   := listReadU16LE bytes 18
  let eVersion   := listReadU32LE bytes 20
  let eEntry     := listReadU64LE bytes 24
  let ePhoff     := listReadU64LE bytes 32
  let eShoff     := listReadU64LE bytes 40
  let ePhentsize := listReadU16LE bytes 54
  let ePhnum     := listReadU16LE bytes 56
  let eShentsize := listReadU16LE bytes 58
  let eShnum     := listReadU16LE bytes 60
  if eType != 2 then
    .error (toString "ElfImage.parse: expected static ET_EXEC (2), got e_type=" ++ toString (eType) : String)
  if eMachine != cfg.eMachine.toNat then
    .error (toString "ElfImage.parse: expected e_machine=" ++ toString (cfg.eMachine.toNat) ++ toString ", got e_machine=" ++ toString (eMachine) : String)
  if eVersion != 1 then
    .error (toString "ElfImage.parse: expected EV_CURRENT (1), got e_version=" ++ toString (eVersion) : String)
  if ePhentsize != 56 then
    .error (toString "ElfImage.parse: expected e_phentsize=56, got " ++ toString (ePhentsize) : String)
  if ePhnum == 0 then
    .error "ElfImage.parse: e_phnum is 0"
  if ePhnum == 0xffff then
    .error "ElfImage.parse: extended e_phnum (PN_XNUM = 0xffff) is not supported"
  if ePhoff == 0 then
    .error "ElfImage.parse: e_phoff is 0"
  let ePhBytes := ePhnum * 56
  if ePhoff + ePhBytes > fileSize then
    .error "ElfImage.parse: program header table exceeds file size"
  let (regions, phdrVaddr, maxEnd) ←
    parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes ePhnum (bytes.drop ePhoff) [] 0#64 0
  let symbols ← parseSymtab bytes fileSize eShoff eShentsize eShnum
  let img : ElfImage :=
    { entry     := BitVec.ofNat 64 eEntry
      phdrVaddr := phdrVaddr
      phent     := 56
      phnum     := ePhnum
      segments  := regions
      brkStart  := BitVec.ofNat 64 maxEnd
      symbols   := symbols }
  if !img.WellFormedFor cfg then
    .error "ElfImage.parse: resulting segment layout failed WellFormed check (overlapping segments or invalid entry)"
  pure img

/-! ## Deterministic Linux Initial Stack & Auxiliary Vector Construction -/

/-- Pack a list of NUL-terminated byte strings into a flat byte buffer starting at `baseAddr`,
    returning `(endOffset, flatBytes, stringAddresses)`. -/
def packCStringList (baseAddr : BitVec 64) (strs : List (List (BitVec 8))) :
    Nat × List (BitVec 8) × List (BitVec 64) :=
  strs.foldl
    (fun (off, accBytes, accAddrs) s =>
      let entry := s ++ [0#8]
      let addr := baseAddr + BitVec.ofNat 64 off
      (off + entry.length, accBytes ++ entry, accAddrs ++ [addr]))
    (0, [], [])

/-- Linux `setup_arg_pages` (`fs/exec.c:703`) initial downward stack VMA expansion (`128 KiB = 32`
    4 KiB pages). At `execve(2)` time, Linux charges only `PT_LOAD` segments plus the actually
    mapped initial stack VMA against `RLIMIT_AS`, not the full `8 MiB` `RLIMIT_STACK` window. -/
def INITIAL_STACK_EXPAND : Nat := 131072

/-- Compute `(padBelow, padAbove)` for `buildInitialStackFor` given `top`, `strBlockLen`
    (bytes of `argv` + `envp` + `execfn` + 8-byte sentinel), `platformLen`, and `layout`:
    - `padBelow`: zero bytes between `AT_RANDOM + 16` and `AT_PLATFORM`.
    - `padAbove`: zero bytes between `AT_PLATFORM + platformLen` and `argv[0]`.
    For `.linux aslrShift`: `padBelow = 0` and `padAbove` aligns `top - strBlockLen - aslrShift`
    down to 16 bytes (matching `fs/binfmt_elf.c:192` + `arch/arm64/kernel/process.c:813`).
    For `.qemu`: `padAbove = 0` and `padBelow` aligns `platformLen + strBlockLen` up to 16 bytes
    (matching `qemu-aarch64` `linux-user/elfload.c`). -/
def stackInfoPadding (top strBlockLen platformLen : Nat) : StackInfoLayout → Nat × Nat
  | .linux aslrShift =>
    let argvBase := top - strBlockLen
    let alignedAbove := ((argvBase - aslrShift) / 16) * 16
    (0, argvBase - alignedAbove)
  | .qemu =>
    let raw := platformLen + strBlockLen
    (alignUp16 raw - raw, 0)

/-- Initial stack VMA size charged against `RLIMIT_AS` at `execve(2)` time
    (`fs/exec.c:703-719` `setup_arg_pages` + `fs/binfmt_elf.c:318` `find_extend_vma_locked`):
    the actually mapped initial stack pages covering `[sp, stackTop)` plus the `128 KiB`
    (`INITIAL_STACK_EXPAND`) initial downward expansion, capped at `stackSize`. -/
def initialMappedStackBytes (inputs : ProcessInputs) (spNat : Nat) : Nat :=
  let strBlockLen :=
    (inputs.argv.foldl (fun n s => n + s.length + 1) 0) +
    (inputs.envp.foldl (fun n s => n + s.length + 1) 0) +
    (inputs.execfn.length + 1) + 8
  let argPages := pageAlignUp strBlockLen
  let framePages := pageAlignUp (inputs.init.stackTop.toNat - spNat)
  Nat.min inputs.init.stackSize (Nat.max framePages (argPages + INITIAL_STACK_EXPAND))

/-- Construct the initial Linux user stack frame (`[sp, stackTop)`) for `cfg`, `img`, and `inputs`,
    parameterized by `inputs.init.stackLayout` so both real Linux (`fs/binfmt_elf.c:192-309`
    `create_elf_tables` + `arch_align_stack`) and `qemu-aarch64` (`linux-user/elfload.c`) are
    soundly covered:
    - Top of stack (`[infoBase, stackTop)`): 16-byte `AT_RANDOM` buffer at `infoBase`, `padBelow`
      zero bytes, `cfg.platformBytes` (`AT_PLATFORM`), `padAbove` zero bytes, NUL-terminated
      `argv` strings, NUL-terminated `envp` strings, NUL-terminated `inputs.execfn` string
      (`AT_EXECFN`), and the 8-byte top-of-stack zero sentinel word (`sizeof(void *)`).
    - Frame table (`[sp, infoBase)`): `argc`, `argv[0..argc-1]`, `NULL`, `envp[0..envc-1]`, `NULL`,
      and `auxv` `(a_type, a_val)` pairs ending with `(AT_NULL, 0)`, followed by `tablePadLen < 16`
      zero alignment bytes so `sp = (infoBase - unpaddedBytes) & ~15` (`sp % 16 == 0`, matching
      `STACK_ROUND` in `fs/binfmt_elf.c:150,301`). -/
def buildInitialStackFor (cfg : ElfArchConfig) (img : ElfImage) (inputs : ProcessInputs) :
    Except String (BitVec 64 × Snapshot.Region) := do
  if inputs.init.auxv.randomBytes.length != 16 then
    .error "buildInitialStack: auxv.randomBytes must be exactly 16 bytes"
  if inputs.argv.any (fun s => s.contains 0#8) then
    .error "buildInitialStack: argv string contains embedded NUL byte"
  if inputs.envp.any (fun s => s.contains 0#8) then
    .error "buildInitialStack: envp string contains embedded NUL byte"
  if inputs.execfn.contains 0#8 then
    .error "buildInitialStack: execfn string contains embedded NUL byte"
  let top := inputs.init.stackTop.toNat
  if top % Obj.pageSize != 0 || inputs.init.stackSize == 0 || inputs.init.stackSize % Obj.pageSize != 0 then
    .error "buildInitialStack: stackTop and stackSize must be non-zero multiples of pageSize"
  if inputs.init.stackSize > top then
    .error "buildInitialStack: stack underflows address space"
  let layoutShift := match inputs.init.stackLayout with | .linux s => s | .qemu => 0
  if layoutShift ≥ Obj.pageSize then
    .error "buildInitialStack: linux aslrShift must be < pageSize"
  let stackBase := top - inputs.init.stackSize
  if img.brkStart.toNat > stackBase then
    .error "buildInitialStack: stack overlaps image or brkStart"
  let platformBytes : List (BitVec 8) := cfg.platformBytes
  let execfnBytes : List (BitVec 8) := inputs.execfn ++ [0#8]
  let topSentinelBytes : List (BitVec 8) := List.replicate 8 0#8
  let strBlockLen :=
    (inputs.argv.foldl (fun n s => n + s.length + 1) 0) +
    (inputs.envp.foldl (fun n s => n + s.length + 1) 0) +
    execfnBytes.length + topSentinelBytes.length
  if strBlockLen + layoutShift > inputs.init.stackSize then
    .error "buildInitialStack: argv/envp strings exceed stackSize"
  let (padBelow, padAbove) := stackInfoPadding top strBlockLen platformBytes.length inputs.init.stackLayout
  let infoLen := 16 + padBelow + platformBytes.length + padAbove + strBlockLen
  if infoLen > inputs.init.stackSize then
    .error "buildInitialStack: argv/envp strings exceed stackSize"
  let infoBaseNat := top - infoLen
  let infoBase := BitVec.ofNat 64 infoBaseNat
  let randomAddr := infoBase
  let platformAddr := infoBase + BitVec.ofNat 64 (16 + padBelow)
  let argvBase := platformAddr + BitVec.ofNat 64 (platformBytes.length + padAbove)
  let (off1, argvBytes, argvAddrs) := packCStringList argvBase inputs.argv
  let envpBase := argvBase + BitVec.ofNat 64 off1
  let (off2, envpBytes, envpAddrs) := packCStringList envpBase inputs.envp
  let execfnAddr := envpBase + BitVec.ofNat 64 off2
  let infoBytes :=
    inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
    platformBytes ++ List.replicate padAbove 0#8 ++
    argvBytes ++ envpBytes ++ execfnBytes ++ topSentinelBytes
  let auxvPairs : List (BitVec 64 × BitVec 64) :=
    [ (AuxvTag.phdr,     img.phdrVaddr)
    , (AuxvTag.phent,    BitVec.ofNat 64 img.phent)
    , (AuxvTag.phnum,    BitVec.ofNat 64 img.phnum)
    , (AuxvTag.pagesz,   BitVec.ofNat 64 Obj.pageSize)
    , (AuxvTag.base,     0#64)
    , (AuxvTag.flags,    0#64)
    , (AuxvTag.entry,    img.entry)
    , (AuxvTag.uid,      inputs.init.auxv.uid)
    , (AuxvTag.euid,     inputs.init.auxv.euid)
    , (AuxvTag.gid,      inputs.init.auxv.gid)
    , (AuxvTag.egid,     inputs.init.auxv.egid)
    , (AuxvTag.platform, platformAddr)
    , (AuxvTag.hwcap,    inputs.init.auxv.hwcap)
    , (AuxvTag.clktck,   100#64)
    , (AuxvTag.secure,   inputs.init.auxv.secure)
    , (AuxvTag.random,   randomAddr)
    , (AuxvTag.hwcap2,   inputs.init.auxv.hwcap2)
    , (AuxvTag.execfn,   execfnAddr) ] ++
    inputs.init.auxv.extra ++
    [ (AuxvTag.null,     0#64) ]
  let headerWords : List (BitVec 64) :=
    [BitVec.ofNat 64 inputs.argv.length] ++ argvAddrs ++ [0#64] ++ envpAddrs ++ [0#64]
  let auxvWords : List (BitVec 64) :=
    auxvPairs.flatMap fun (t, v) => [t, v]
  let unpaddedWords := headerWords ++ auxvWords
  let unpaddedBytes : List (BitVec 8) := unpaddedWords.flatMap (Obj.bytesLE 8)
  if unpaddedBytes.length + infoBytes.length > inputs.init.stackSize then
    .error "buildInitialStack: initial stack frame exceeds stackSize"
  let spUnaligned := infoBaseNat - unpaddedBytes.length
  let tablePadLen := spUnaligned % 16
  let tableBytes : List (BitVec 8) := unpaddedBytes ++ List.replicate tablePadLen 0#8
  if tableBytes.length + infoBytes.length > inputs.init.stackSize then
    .error "buildInitialStack: initial stack frame exceeds stackSize"
  let spNat := spUnaligned - tablePadLen
  let sp := BitVec.ofNat 64 spNat
  let stackRegion : Snapshot.Region :=
    { start := sp
      perm  := Perm.rw
      bytes := tableBytes ++ infoBytes }
  pure (sp, stackRegion)

/-! ## Initial File-System & Standard-Stream State (`initFsState`) -/

/-- Construct the initial `FsState` from `inputs`:
    - `fd 0` is open `.rdonly` (`kind := .stdio`) at offset `0` backed by `fs.stdin = inputs.stdin`;
    - `fd 1` and `fd 2` are open `.wronly` (`kind := .stdio`) streams;
    - `entries` contains only CWD (`[] = .dir`), non-empty path prefixes of `inputs.dirs`, strict
      ancestor prefixes of `inputs.files`, and each `(p, bs)` in `inputs.files` whose
      `normalizePath p` is non-empty under `normalizePath p` (entries normalizing to `[]` are
      skipped so root/CWD `[]` stays `.dir` bound to `rootInodeId`; standard streams never pollute
      the CWD file namespace). -/
def initFsState (inputs : ProcessInputs) : FsState :=
  let treeDirs := inputs.dirs.foldl
    (fun t d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) t) ({} : FsTree)
  let treeFiles := inputs.files.foldl
    (fun t (p, bs) =>
      let norm := normalizePath p
      if norm.isEmpty then t
      else
        let withAnc := ((FsPath.nonEmptyPrefixes norm).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) t
        withAnc.setEntry norm (some (.file bs))) treeDirs
  let initOfds : OfdId → Option OpenFileDesc
    | 0 => some { accMode := .rdonly, append := false, offset := 0, kind := .stdio }
    | 1 => some { accMode := .wronly, append := false, offset := 0, kind := .stdio }
    | 2 => some { accMode := .wronly, append := false, offset := 0, kind := .stdio }
    | _ => none
  { proc := ProcFsState.initStdio
    kernel := {
      tree        := treeFiles
      ofds        := initOfds
      nextOfd     := 3
      pipes       := fun _ => none
      nextPipe    := 0
      stdin       := inputs.stdin
      stdinQueue  := []
      stdinPos    := 0
      stdinKind   := inputs.stdinKind
      stdoutKind  := inputs.stdoutKind
      stderrKind  := inputs.stderrKind
      ttyWinsize  := inputs.ttyWinsize
      ttyTermios  := inputs.ttyTermios
      stdinFlags  := inputs.stdinFlags
      stdoutFlags := inputs.stdoutFlags
      stderrFlags := inputs.stderrFlags
    } }

end AsmCore.Process
