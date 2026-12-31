/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/Assumptions.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Types
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Abi

/-!
# Shared Linux `execve(2)` Input Validity (`AsmCore.Process.Assumptions`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Architecture-parameterized (`ArchAssumptions`), Linux-faithful,
  decidable preconditions on `ProcessInit` and `ProcessInputs` (`ArgsValid` `A1`–`A5`,
  `AuxvValidFor` `X1`–`X5`, `StackValidFor` `S1`–`S5`, `ProcessInit.ValidFor`, `SegValid`,
  `InputPathValid`, `FsValid` `F1`–`F6`, `ProcessInputs.ValidFor`) with kernel `Decidable`
  instances.
- **Linux Kernel Configuration & VM Assumptions (Implicit Host-Kernel Preconditions)**:
  - **Page size & VA width**: 4 KiB `PAGE_SIZE` (`Obj.pageSize = 4096`) and 48-bit user VA space
    (`TASK_SIZE_64 = 2 ^ 48` on AArch64, canonical 47-bit `TASK_SIZE_MAX = 2 ^ 47 - 4096` on
    x86-64).
  - **`CONFIG_TRANSPARENT_HUGEPAGE=y` and `CONFIG_SWAP=y`** (`AsmCore/Syscalls/Mm/Madvise.lean`):
    `madvise` assumes a standard Linux kernel configured with `CONFIG_TRANSPARENT_HUGEPAGE=y`
    (so `MADV_HUGEPAGE` / `MADV_NOHUGEPAGE` do not fail with `-EINVAL`) and `CONFIG_SWAP=y`
    (so `MADV_WILLNEED` on private anonymous VMAs does not fail with `-EBADF` via
    `madvise_vma_behavior`), and assumes VMA-flag hints (`MADV_NORMAL`, `MADV_DONTFORK`,
    `MADV_WIPEONFORK`, etc.) do not hit transient VMA-split `-EAGAIN` (`mm/madvise.c:1441-1448`).
  - **`brk` stack guard gap (`BRK_GUARD_GAP`)** (`AsmCore/Syscalls/Mm/Mmap.lean`): `execBrk`
    enforces a uniform `BRK_GUARD_GAP = 256 * PAGE_SIZE` (`1 MiB`) clearance between the expanded
    `brk` end and any mapped byte above it (matching Linux's default `stack_guard_gap = 256` pages
    in `mm/mmap.c`, simplified uniformly across both `VM_GROWSDOWN` stack VMAs — where Linux's
    `vm_start_gap` checks 256 pages below `vm_start` — and adjacent anonymous mappings).
-/

@[expose] public section

namespace AsmCore.Process

/-! ## 1. Linux Kernel `execve(2)`, Stack, and Filesystem Constants -/

/-- Architecture-specific parameters for Linux `execve(2)` validity assumptions:
    - `taskSize`: canonical user virtual-address ceiling (`TASK_SIZE`),
    - `hwcapMask`: required baseline `AT_HWCAP` feature bits guaranteed by the ISA model,
    - `minsigstkszMax`: hardware signal-frame upper bound on optional `AT_MINSIGSTKSZ` (`51`). -/
structure ArchAssumptions where
  taskSize       : Nat
  hwcapMask      : BitVec 64
  minsigstkszMax : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Per-argument / per-environment string byte ceiling including trailing NUL (`131,072 = 32` 4 KiB
    pages; `include/uapi/linux/binfmts.h` `#define MAX_ARG_STRLEN (PAGE_SIZE * 32)`, enforced by
    `valid_arg_len` in `fs/exec.c`). -/
def MAX_ARG_STRLEN : Nat := 32 * Obj.pageSize

/-- Floor of the `execve` argument/environment area (`131,072` bytes;
    `include/uapi/linux/limits.h` `#define ARG_MAX 131072`, used as the lower floor in
    `bprm_stack_limits` in `fs/exec.c`). -/
def ARG_MAX : Nat := 131072

/-- Default user `RLIMIT_STACK` (`8 MiB = 8 * 1024 * 1024`;
    `include/uapi/linux/resource.h` `#define _STK_LIM (8*1024*1024)`). `bprm_stack_limits` in
    `fs/exec.c` caps the `execve` argument/environment area at `_STK_LIM / 4 * 3 = 6 MiB`. -/
def STK_LIM : Nat := 8 * 1024 * 1024

/-- Maximum initial user stack mapping size (`128 MiB = 128 * 1024 * 1024`, i.e. 16× `_STK_LIM`;
    `include/uapi/linux/resource.h` `_STK_LIM`, `fs/binfmt_elf.c` `setup_arg_pages`). -/
def STACK_SIZE_MAX : Nat := 128 * 1024 * 1024

/-- Minimum base address `stackTop - stackSize` of the initial user stack (`2 ^ 38 = 256 GiB`). -/
def STACK_BASE_MIN : Nat := 2 ^ 38

/-- Effective `execve` argument + environment byte budget computed by `bprm_stack_limits` in
    `fs/exec.c` for `rlim_stack.rlim_cur = stackSize`:
    `max ARG_MAX (min (STK_LIM / 4 * 3) (stackSize / 4))`. -/
def argLimit (stackSize : Nat) : Nat :=
  max ARG_MAX (min (STK_LIM / 4 * 3) (stackSize / 4))

/-- Total bytes charged against `argLimit` by `fs/exec.c` (`copy_string_kernel` for
    `bprm->filename`, `copy_strings` for `argv` and `envp`, plus one 8-byte pointer slot per
    `argv` and `envp` entry in `bprm_stack_limits` / `acct_arg_size`). -/
def argBytes (i : ProcessInputs) : Nat :=
  (i.execfn.length + 1) +
  i.argv.foldl (fun n s => n + (s.length + 1)) 0 +
  i.envp.foldl (fun n s => n + (s.length + 1)) 0 +
  8 * (i.argv.length + i.envp.length)

/-- The 18 fixed non-null `AT_*` auxiliary-vector tags emitted unconditionally by
    `buildInitialStackFor`. -/
def AuxvTag.fixedTags : List (BitVec 64) :=
  [ AuxvTag.phdr, AuxvTag.phent, AuxvTag.phnum, AuxvTag.pagesz, AuxvTag.base, AuxvTag.flags
  , AuxvTag.entry, AuxvTag.uid, AuxvTag.euid, AuxvTag.gid, AuxvTag.egid, AuxvTag.platform
  , AuxvTag.hwcap, AuxvTag.clktck, AuxvTag.secure, AuxvTag.random, AuxvTag.hwcap2, AuxvTag.execfn ]

/-! ## 2. Layered Validity Predicates (`ArgsValid`, `AuxvValidFor`, `StackValidFor`, `FsValid`) -/

/-- `A1`–`A5`: Linux `execve(2)` invariants on `argv`, `envp`, and `execfn`. -/
structure ArgsValid (i : ProcessInputs) : Prop where
  /-- `A1`: `argc ≥ 1` (`fs/exec.c` `do_execveat_common`, commit `dcd46d897adb`). -/
  argc_pos   : i.argv ≠ []
  /-- `A2`: C-string inputs contain no embedded NUL bytes (`fs/exec.c` `copy_strings`, `fs/namei.c`). -/
  no_nul     : (∀ s ∈ i.argv, 0#8 ∉ s) ∧ (∀ s ∈ i.envp, 0#8 ∉ s) ∧ 0#8 ∉ i.execfn
  /-- `A3`: Every `argv` and `envp` string (with NUL) fits within `MAX_ARG_STRLEN` (`valid_arg_len`). -/
  strlen     : ∀ s ∈ i.argv ++ i.envp, s.length + 1 ≤ MAX_ARG_STRLEN
  /-- `A4`: Executed filename (with NUL) fits within `PATH_MAX` (`fs/namei.c` `getname_flags`). -/
  execfn_len : i.execfn.length < PATH_MAX
  /-- `A5`: Total string + pointer bytes fit within `bprm_stack_limits` (`-E2BIG` guard). -/
  total      : argBytes i ≤ argLimit i.init.stackSize

/-- `X1`–`X5`: Linux `create_elf_tables` (`fs/binfmt_elf.c`) and target CPU feature invariants on
    `AuxvConfig` parameterized by `arch : ArchAssumptions`. -/
structure AuxvValidFor (arch : ArchAssumptions) (a : AuxvConfig) : Prop where
  /-- `X1`: `AT_RANDOM` points to exactly 16 random seed bytes (`u_rand_bytes` in `create_elf_tables`). -/
  random16          : a.randomBytes.length = 16
  /-- `X2a`: Normal non-elevated execution (`AT_SECURE = 0`; `security/commoncap.c` `cap_bprm_creds_from_file`). -/
  nonsecure         : a.secure = 0#64
  /-- `X2b`: Non-setugid credentials implied on Linux by `AT_SECURE = 0`. -/
  no_setugid        : a.uid = a.euid ∧ a.gid = a.egid
  /-- `X3a`: At most 6 optional/arch auxiliary-vector entries beyond the 18 fixed tags. -/
  extra_le          : a.extra.length ≤ 6
  /-- `X3b`: Extra `AT_*` tags are pairwise distinct, disjoint from the 18 fixed tags, and non-null. -/
  extra_fresh       : (a.extra.map Prod.fst).Pairwise (· ≠ ·) ∧
                      ∀ e ∈ a.extra, e.1 ∉ AuxvTag.fixedTags ∧ e.1 ≠ 0#64
  /-- `X3c`: No `AT_SYSINFO_EHDR` (`33`, `include/uapi/linux/auxvec.h`) entry: the model maps no
      `[vdso]` image, so programs take their kernel syscall fallbacks. -/
  no_vdso           : ∀ e ∈ a.extra, e.1 ≠ 33#64
  /-- `X4`: Target-CPU baseline `AT_HWCAP` feature bits required by `arch.hwcapMask`. -/
  hwcap_required    : a.hwcap &&& arch.hwcapMask = arch.hwcapMask
  /-- `X5`: Hardware signal-frame ceiling on optional `AT_MINSIGSTKSZ` (`51`,
      `include/uapi/linux/auxvec.h:35`): when present in `a.extra`, `e.2.toNat ≤ arch.minsigstkszMax`. -/
  minsigstksz_bound : ∀ e ∈ a.extra, e.1 = 51#64 → e.2.toNat ≤ arch.minsigstkszMax
  /-- `X6`: Unprivileged (non-root) credentials: the file-system model enforces owner-only DAC
      (`generic_permission` without `CAP_DAC_OVERRIDE` / `CAP_DAC_READ_SEARCH`), so `euid = 0`
      runs, where root bypasses `-EACCES`, are out of scope. -/
  nonroot           : a.euid ≠ 0#64

/-- Valid initial stack info-block layout (`S6`): Linux `arch_align_stack`
    (`arch/arm64/kernel/process.c:816`) subtracts `get_random_u32_below(PAGE_SIZE)`
    (`aslrShift < Obj.pageSize`), while `qemu-aarch64` (`linux-user/elfload.c`) is
    unconditionally valid. -/
def StackInfoLayout.Valid : StackInfoLayout → Prop
  | .linux aslrShift => aslrShift < Obj.pageSize
  | .qemu => True

/-- `S1`–`S6`: Linux user stack geometry (`fs/exec.c` `setup_arg_pages`,
    `fs/binfmt_elf.c` `load_elf_binary` + `create_elf_tables`, `arch/arm64/kernel/process.c`
    `arch_align_stack`, `mm/vma.c` `acct_stack_growth`, `include/uapi/linux/resource.h` `_STK_LIM`)
    parameterized by `arch : ArchAssumptions`. -/
structure StackValidFor (arch : ArchAssumptions) (init : ProcessInit) : Prop where
  /-- `S1`: `stackTop` is 4 KiB page-aligned and at most `arch.taskSize`. -/
  top_aligned  : init.stackTop.toNat % Obj.pageSize = 0 ∧ init.stackTop.toNat ≤ arch.taskSize
  /-- `S2`: `stackSize` is 4 KiB page-aligned and does not underflow `stackTop`. -/
  size_aligned : init.stackSize % Obj.pageSize = 0 ∧ init.stackSize ≤ init.stackTop.toNat
  /-- `S3`: `8 MiB` stack floor (`STK_LIM`). -/
  size_floor   : STK_LIM ≤ init.stackSize
  /-- `S4`: `128 MiB` stack ceiling (`STACK_SIZE_MAX = 16 * STK_LIM`). -/
  size_ceil    : init.stackSize ≤ STACK_SIZE_MAX
  /-- `S5`: Stack base `stackTop - stackSize` sits in upper user VA space (`≥ STACK_BASE_MIN`). -/
  base_floor   : STACK_BASE_MIN ≤ init.stackTop.toNat - init.stackSize
  /-- `S6`: Initial stack info-block layout covers Linux `arch_align_stack` (`aslrShift < 4096`)
      and `qemu-aarch64` (`linux-user/elfload.c`). -/
  layout_valid : init.stackLayout.Valid

/-- `R1`–`R3`: Standard Linux boot-time soft resource limits (`include/asm-generic/resource.h`
    `INIT_RLIMITS`): `RLIMIT_AS = RLIM_INFINITY`, `RLIMIT_DATA = RLIM_INFINITY`, and
    `RLIMIT_FSIZE = RLIM_INFINITY`. Specifications targeting finite resource ceilings can
    quantify over `inputs.init.rlimits` directly without `RlimitsValid`. -/
structure RlimitsValid (r : ResourceLimits) : Prop where
  /-- `R1`: Unbounded `RLIMIT_AS` (`RLIM_INFINITY`). -/
  as_unbounded    : r.rlimAs = none
  /-- `R2`: Unbounded `RLIMIT_DATA` (`RLIM_INFINITY`). -/
  data_unbounded  : r.rlimData = none
  /-- `R3`: Unbounded `RLIMIT_FSIZE` (`RLIM_INFINITY`). -/
  fsize_unbounded : r.rlimFsize = none

/-- Shared trusted Linux-validity predicate on process-initialization choices `init : ProcessInit`
    under `arch : ArchAssumptions` (`AuxvValidFor arch init.auxv ∧ StackValidFor arch init ∧
    RlimitsValid init.rlimits ∧ init.initSigMask = 0#64`; `init.exclFails` and `init.stackLayout`
    within `S6` are intentionally quantified universally). Specifications modeling a non-empty
    inherited signal mask across `execve(2)` can use `ProcessInit.ValidWithSigMaskFor` instead. -/
def ProcessInit.ValidFor (arch : ArchAssumptions) (init : ProcessInit) : Prop :=
  AuxvValidFor arch init.auxv ∧ StackValidFor arch init ∧ RlimitsValid init.rlimits ∧
  init.initSigMask = 0#64

/-- Like `ProcessInit.ValidFor`, but leaves `init.initSigMask` unconstrained so specifications can
    quantify over or pin an inherited `execve(2)` signal mask (e.g. blocking `SIGTERM`/`SIGINT`
    until signal handlers are installed). -/
def ProcessInit.ValidWithSigMaskFor (arch : ArchAssumptions) (init : ProcessInit) : Prop :=
  AuxvValidFor arch init.auxv ∧ StackValidFor arch init ∧ RlimitsValid init.rlimits

/-- One canonical POSIX pathname segment: non-empty, neither `"."` nor `".."`, containing only
    non-NUL single-byte characters (`< 256`) without `'/'`, and at most `NAME_MAX = 255` characters
    (`include/uapi/linux/limits.h`). -/
def SegValid (seg : String) : Prop :=
  seg ≠ "" ∧ seg ≠ "." ∧ seg ≠ ".." ∧
  (∀ c ∈ seg.toList, c ≠ '/' ∧ c.toNat ≠ 0 ∧ c.toNat < 256) ∧
  seg.length ≤ NAME_MAX

/-- An initial `dirs`/`files` path is relative, non-empty, and canonical (`normalizePath p = splitSlash p`). -/
def InputPathValid (p : String) : Prop :=
  hasLeadingSlash p = false ∧ splitSlash p ≠ [] ∧ ∀ seg ∈ splitSlash p, SegValid seg

/-- `F1`–`F6`: Consistency invariant on initial working-directory tree inputs (`dirs`, `files`),
    ensuring `initFsState` represents a well-formed POSIX directory tree. -/
structure FsValid (i : ProcessInputs) : Prop where
  /-- `F1`–`F2`: Every `dirs` and `files` key is relative, canonical, and componentwise valid. -/
  paths     : (∀ d ∈ i.dirs, InputPathValid d) ∧ (∀ f ∈ i.files, InputPathValid f.1)
  /-- `F3`: Normalised regular-file paths are pairwise distinct. -/
  nodup     : (i.files.map (fun f => normalizePath f.1)).Pairwise (· ≠ ·)
  /-- `F4`: Every regular file has byte length at most `MAX_LFS_FILESIZE` (`2 ^ 63 - 1`). -/
  file_size : ∀ f ∈ i.files, f.2.length ≤ MAX_LFS_FILESIZE
  /-- `F5`: No regular file path is equal to or a prefix of any directory path. -/
  no_clash  : ∀ f ∈ i.files, ∀ d ∈ i.dirs, ¬ (normalizePath f.1 <+: normalizePath d)
  /-- `F6`: No regular file path is a strict prefix of another regular file path. -/
  no_nest   : ∀ f ∈ i.files, ∀ g ∈ i.files,
                normalizePath f.1 <+: normalizePath g.1 → normalizePath f.1 = normalizePath g.1

/-- Shared trusted Linux-validity predicate on `execve(2)` `ProcessInputs` under
    `arch : ArchAssumptions`. `stdin` and `init.exclFails` are intentionally unconstrained. -/
def ProcessInputs.ValidFor (arch : ArchAssumptions) (i : ProcessInputs) : Prop :=
  ArgsValid i ∧ i.init.ValidFor arch ∧ FsValid i

/-- Like `ProcessInputs.ValidFor`, but leaves `i.init.initSigMask` unconstrained so reactive
    signal specifications can model inherited signal masks cleanly. -/
def ProcessInputs.ValidWithSigMaskFor (arch : ArchAssumptions) (i : ProcessInputs) : Prop :=
  ArgsValid i ∧ i.init.ValidWithSigMaskFor arch ∧ FsValid i

/-! ## 3. Kernel `Decidable` Instances -/

instance (seg : String) : Decidable (SegValid seg) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance (p : String) : Decidable (InputPathValid p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (i : ProcessInputs) : Decidable (ArgsValid i) :=
  match (inferInstance :
      Decidable (i.argv ≠ [] ∧
        ((∀ s ∈ i.argv, 0#8 ∉ s) ∧ (∀ s ∈ i.envp, 0#8 ∉ s) ∧ 0#8 ∉ i.execfn) ∧
        (∀ s ∈ i.argv ++ i.envp, s.length + 1 ≤ MAX_ARG_STRLEN) ∧
        i.execfn.length < PATH_MAX ∧
        argBytes i ≤ argLimit i.init.stackSize)) with
  | isTrue ⟨h1, h2, h3, h4, h5⟩ => isTrue ⟨h1, h2, h3, h4, h5⟩
  | isFalse hnot => isFalse fun h => hnot ⟨h.1, h.2, h.3, h.4, h.5⟩

instance (arch : ArchAssumptions) (a : AuxvConfig) : Decidable (AuxvValidFor arch a) :=
  match (inferInstance :
      Decidable (a.randomBytes.length = 16 ∧
        a.secure = 0#64 ∧
        (a.uid = a.euid ∧ a.gid = a.egid) ∧
        a.extra.length ≤ 6 ∧
        ((a.extra.map Prod.fst).Pairwise (· ≠ ·) ∧
          ∀ e ∈ a.extra, e.1 ∉ AuxvTag.fixedTags ∧ e.1 ≠ 0#64) ∧
        (∀ e ∈ a.extra, e.1 ≠ 33#64) ∧
        a.hwcap &&& arch.hwcapMask = arch.hwcapMask ∧
        (∀ e ∈ a.extra, e.1 = 51#64 → e.2.toNat ≤ arch.minsigstkszMax) ∧
        a.euid ≠ 0#64)) with
  | isTrue ⟨h1, h2, h3, h4, h5, h33, h6, h7, h8⟩ => isTrue ⟨h1, h2, h3, h4, h5, h33, h6, h7, h8⟩
  | isFalse hnot => isFalse fun h => hnot ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

instance : DecidablePred StackInfoLayout.Valid
  | .linux aslrShift => inferInstanceAs (Decidable (aslrShift < Obj.pageSize))
  | .qemu => isTrue trivial

instance (arch : ArchAssumptions) (init : ProcessInit) : Decidable (StackValidFor arch init) :=
  match (inferInstance :
      Decidable ((init.stackTop.toNat % Obj.pageSize = 0 ∧ init.stackTop.toNat ≤ arch.taskSize) ∧
        (init.stackSize % Obj.pageSize = 0 ∧ init.stackSize ≤ init.stackTop.toNat) ∧
        STK_LIM ≤ init.stackSize ∧
        init.stackSize ≤ STACK_SIZE_MAX ∧
        STACK_BASE_MIN ≤ init.stackTop.toNat - init.stackSize ∧
        init.stackLayout.Valid)) with
  | isTrue ⟨h1, h2, h3, h4, h5, h6⟩ => isTrue ⟨h1, h2, h3, h4, h5, h6⟩
  | isFalse hnot => isFalse fun h => hnot ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

instance (r : ResourceLimits) : Decidable (RlimitsValid r) :=
  match (inferInstance : Decidable (r.rlimAs = none ∧ r.rlimData = none ∧ r.rlimFsize = none)) with
  | isTrue ⟨h1, h2, h3⟩ => isTrue ⟨h1, h2, h3⟩
  | isFalse hnot => isFalse fun h => hnot ⟨h.1, h.2, h.3⟩

instance (arch : ArchAssumptions) (init : ProcessInit) : Decidable (init.ValidFor arch) :=
  inferInstanceAs (Decidable (AuxvValidFor arch init.auxv ∧ StackValidFor arch init ∧ RlimitsValid init.rlimits ∧ init.initSigMask = 0#64))

instance (arch : ArchAssumptions) : DecidablePred (ProcessInit.ValidFor arch) :=
  fun init => inferInstanceAs (Decidable (init.ValidFor arch))

instance (arch : ArchAssumptions) (init : ProcessInit) : Decidable (init.ValidWithSigMaskFor arch) :=
  inferInstanceAs (Decidable (AuxvValidFor arch init.auxv ∧ StackValidFor arch init ∧ RlimitsValid init.rlimits))

instance (arch : ArchAssumptions) : DecidablePred (ProcessInit.ValidWithSigMaskFor arch) :=
  fun init => inferInstanceAs (Decidable (init.ValidWithSigMaskFor arch))

instance (i : ProcessInputs) : Decidable (FsValid i) :=
  match (inferInstance :
      Decidable (((∀ d ∈ i.dirs, InputPathValid d) ∧ (∀ f ∈ i.files, InputPathValid f.1)) ∧
        (i.files.map (fun f => normalizePath f.1)).Pairwise (· ≠ ·) ∧
        (∀ f ∈ i.files, f.2.length ≤ MAX_LFS_FILESIZE) ∧
        (∀ f ∈ i.files, ∀ d ∈ i.dirs, ¬ (normalizePath f.1 <+: normalizePath d)) ∧
        (∀ f ∈ i.files, ∀ g ∈ i.files,
          normalizePath f.1 <+: normalizePath g.1 → normalizePath f.1 = normalizePath g.1))) with
  | isTrue ⟨h1, h2, h3, h4, h5⟩ => isTrue ⟨h1, h2, h3, h4, h5⟩
  | isFalse hnot => isFalse fun h => hnot ⟨h.1, h.2, h.3, h.4, h.5⟩

instance (arch : ArchAssumptions) (i : ProcessInputs) : Decidable (i.ValidFor arch) :=
  inferInstanceAs (Decidable (ArgsValid i ∧ i.init.ValidFor arch ∧ FsValid i))

instance (arch : ArchAssumptions) : DecidablePred (ProcessInputs.ValidFor arch) :=
  fun i => inferInstanceAs (Decidable (i.ValidFor arch))

instance (arch : ArchAssumptions) (i : ProcessInputs) : Decidable (i.ValidWithSigMaskFor arch) :=
  inferInstanceAs (Decidable (ArgsValid i ∧ i.init.ValidWithSigMaskFor arch ∧ FsValid i))

instance (arch : ArchAssumptions) : DecidablePred (ProcessInputs.ValidWithSigMaskFor arch) :=
  fun i => inferInstanceAs (Decidable (i.ValidWithSigMaskFor arch))

end AsmCore.Process
