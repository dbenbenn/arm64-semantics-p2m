/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/Types.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_ExecStatus
public import Definitions.Def_Arm64v101_AsmCore_Linux_State
public import Definitions.Def_Arm64v101_AsmCore_Pure_Align
public import Definitions.Def_Arm64v101_AsmCore_Pure_Bytes

/-!
# ELF Process Types (`AsmCore.Process.Types`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Contiguous mapped byte regions (`Snapshot.Region`, `Snapshot.cellAt`,
  `Snapshot.loadCellAt`), process-level environment inputs (`AuxvTag`, `AuxvConfig`, `ProcessInit`,
  `ProcessInputs`), parsed static ELF64 image (`ElfImage`), and observable process termination
  outcome (`ProcessOutcome`).
-/

@[expose] public section

namespace AsmCore

/-- One contiguous mapped byte region: `bytes` at `[start, start + bytes.length)`, all with `perm`.
    The prefix `[start, start + nonAnonLen)` (0 by default) is backed by an ELF file mapping
    (`anon := false` in `Snapshot.loadCellAt`, matching Linux `fs/binfmt_elf.c` `elf_map` vs
    anonymous `vm_brk_flags` tail). -/
structure Snapshot.Region where
  start      : BitVec 64
  perm       : Perm
  bytes      : List (BitVec 8)
  nonAnonLen : Nat := 0

/-- The permission, default VM metadata, and byte at `a` in the first region containing `a`, if any. -/
def Snapshot.cellAt (regions : List Snapshot.Region) (a : BitVec 64) :
    Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  regions.findSome? fun r =>
    let i := (a - r.start).toNat
    if h : i < r.bytes.length then some (some (r.perm, {}), r.bytes[i]) else none

/-- Process-loader cell lookup: like `Snapshot.cellAt`, clearing `lazyFree := false` and marking
    bytes in the file-backed prefix `i < r.nonAnonLen` with `anon := false`. -/
def Snapshot.loadCellAt (regions : List Snapshot.Region) (a : BitVec 64) :
    Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  regions.findSome? fun r =>
    let i := (a - r.start).toNat
    if h : i < r.bytes.length then
      let vm : LinuxVmMeta := { lazyFree := false, anon := if i < r.nonAnonLen then false else true }
      some (some (r.perm, vm), r.bytes[i])
    else none

end AsmCore

namespace AsmCore.Process

/-! ## Linux Auxiliary Vector Tags (`<elf.h>`) -/

namespace AuxvTag

/-- End of auxiliary vector (`AT_NULL = 0`). -/
def null : BitVec 64 := 0#64
/-- Address of program headers in memory (`AT_PHDR = 3`). -/
def phdr : BitVec 64 := 3#64
/-- Size in bytes of one program header entry (`AT_PHENT = 4`). -/
def phent : BitVec 64 := 4#64
/-- Number of program header entries (`AT_PHNUM = 5`). -/
def phnum : BitVec 64 := 5#64
/-- System page size in bytes (`AT_PAGESZ = 6`, 4096). -/
def pagesz : BitVec 64 := 6#64
/-- Base address of interpreter (`AT_BASE = 7`, 0 for static binaries). -/
def base : BitVec 64 := 7#64
/-- Flags (`AT_FLAGS = 8`, 0). -/
def flags : BitVec 64 := 8#64
/-- Entry point of executable (`AT_ENTRY = 9`). -/
def entry : BitVec 64 := 9#64
/-- Real user ID (`AT_UID = 11`). -/
def uid : BitVec 64 := 11#64
/-- Effective user ID (`AT_EUID = 12`). -/
def euid : BitVec 64 := 12#64
/-- Real group ID (`AT_GID = 13`). -/
def gid : BitVec 64 := 13#64
/-- Effective group ID (`AT_EGID = 14`). -/
def egid : BitVec 64 := 14#64
/-- Address of platform string (`AT_PLATFORM = 15`). -/
def platform : BitVec 64 := 15#64
/-- CPU feature bitmask (`AT_HWCAP = 16`). -/
def hwcap : BitVec 64 := 16#64
/-- Frequency of `times()` (`AT_CLKTCK = 17`, 100 Hz). -/
def clktck : BitVec 64 := 17#64
/-- Boolean secure-execution mode flag (`AT_SECURE = 23`, 0 for normal execution). -/
def secure : BitVec 64 := 23#64
/-- Address of 16 bytes of random seed data (`AT_RANDOM = 25`). -/
def random : BitVec 64 := 25#64
/-- Extended CPU feature bitmask (`AT_HWCAP2 = 26`). -/
def hwcap2 : BitVec 64 := 26#64
/-- Address of filename string executed (`AT_EXECFN = 31`). -/
def execfn : BitVec 64 := 31#64

end AuxvTag

/-! ## Process Environment Inputs (`AuxvConfig`, `ProcessInit`, `ProcessInputs`) -/

/-- Deterministic auxiliary-vector parameters (no ASLR). Image-derived entries (`AT_PHDR`,
    `AT_PHENT`, `AT_PHNUM`, `AT_PAGESZ`, `AT_BASE`, `AT_ENTRY`, `AT_PLATFORM`, `AT_RANDOM`,
    `AT_EXECFN`, `AT_NULL`) are populated automatically by the ELF loader from `ElfImage` and
    the stack layout. -/
structure AuxvConfig where
  /-- 16 deterministic seed bytes placed at the `AT_RANDOM` stack pointer. -/
  randomBytes : List (BitVec 8) := List.replicate 16 0#8
  /-- `AT_HWCAP` feature bitmap. -/
  hwcap       : BitVec 64 := 0x3#64
  /-- `AT_HWCAP2` extended feature bitmap. -/
  hwcap2      : BitVec 64 := 0#64
  /-- `AT_UID`, `AT_EUID`, `AT_GID`, `AT_EGID` (default `1000`, non-setuid execution). -/
  uid         : BitVec 64 := 1000#64
  euid        : BitVec 64 := 1000#64
  gid         : BitVec 64 := 1000#64
  egid        : BitVec 64 := 1000#64
  /-- `AT_SECURE` secure-execution flag (`0` for normal non-elevated execution;
      `security/commoncap.c` `cap_bprm_creds_from_file`, `fs/binfmt_elf.c` `create_elf_tables`). -/
  secure      : BitVec 64 := 0#64
  /-- Additional `(a_type, a_val)` pairs appended before `AT_NULL`. -/
  extra       : List (BitVec 64 × BitVec 64) := []
  deriving DecidableEq, Repr, Inhabited

/-- Default exclusive upper bound (`vma->vm_end` in Linux `fs/exec.c` `setup_arg_pages`) of the
    initial user stack VMA `[stackTop - stackSize, stackTop)` (`0x0000_7fff_ffff_0000`,
    page-aligned, sitting above the `[sp, stackTop)` `execve` entry image, below the canonical
    user limit, and separate from fixed `ET_EXEC` load addresses). -/
def defaultStackTop : BitVec 64 := 0x00007fffffff0000#64

/-- Default user stack mapping size (`8 MiB = 2048` 4 KiB pages; Linux `_STK_LIM` in
    `include/uapi/linux/resource.h`). -/
def defaultStackSize : Nat := 2048 * Obj.pageSize

/-- Initial stack info-block layout between `AT_RANDOM` / `AT_PLATFORM` and `argv[0]`
    (`buildInitialStackFor`):
    - `linux (aslrShift : Nat := 0)`: models Linux `fs/binfmt_elf.c:192-230`
      (`create_elf_tables`) + `arch/arm64/kernel/process.c:813-818` (`arch_align_stack`),
      subtracting `aslrShift` (`0` under `ADDR_NO_RANDOMIZE`, `0..4095` under ASLR) and
      aligning down to 16 bytes *above* `AT_PLATFORM` (`platformBytes`) and `AT_RANDOM`
      (`16` bytes), with `0` padding bytes between `AT_RANDOM` and `AT_PLATFORM`.
    - `qemu`: models `qemu-aarch64` (`linux-user/elfload.c` `create_elf_tables`), placing
      `AT_PLATFORM` immediately below `argv[0]` and aligning `AT_RANDOM` down to 16 bytes by
      inserting `< 16` zero bytes between `AT_RANDOM + 16` and `AT_PLATFORM`. -/
inductive StackInfoLayout where
  | linux (aslrShift : Nat := 0)
  | qemu
  deriving DecidableEq, Repr, Inhabited

/-- Nondeterministic kernel and environment choices made at Linux `execve(2)`
    process-initialization time (`fs/exec.c` `bprm_mm_init` + `setup_arg_pages`,
    `fs/binfmt_elf.c` `load_elf_binary` + `create_elf_tables`, `mm/vma.c` `acct_stack_growth`,
    `include/asm-generic/resource.h` `INIT_RLIMITS`). Fixed-before-execution CPU hardware
    properties live in the ISA-specific `CpuProfile` record rather than `ProcessInit`. -/
structure ProcessInit where
  /-- Auxiliary vector configuration (`AT_RANDOM`, `AT_HWCAP`, credentials, extra tags). -/
  auxv         : AuxvConfig := {}
  /-- Page-aligned exclusive upper bound (`vma->vm_end`) of the initial user stack
      `[stackTop - stackSize, stackTop)`, placed *above* the `[sp, stackTop)` `execve` entry
      image, not at the initial `sp`. -/
  stackTop     : BitVec 64 := defaultStackTop
  /-- Size in bytes of the mapped user stack `[stackTop - stackSize, stackTop)` (`RLIMIT_STACK`
      measured downward from `stackTop = vma->vm_end`). -/
  stackSize    : Nat := defaultStackSize
  /-- Initial stack info-block layout (`linux aslrShift` for real Linux `create_elf_tables` +
      `arch_align_stack`, or `qemu` for `qemu-aarch64` `linux-user/elfload.c`). Whole-binary
      specifications quantify universally over `inputs.init.stackLayout` (subject to
      `StackInfoLayout.Valid`), soundly covering both Linux (with and without ASLR) and QEMU. -/
  stackLayout  : StackInfoLayout := .linux 0
  /-- Available physical memory budget in bytes (`2 ^ 30 = 1 GiB` by default) for dynamic
      writable (`Perm.rw`) page allocations after `PT_LOAD` segments and the user stack are
      mapped at load time. -/
  physMemAvail : Nat := 2 ^ 30
  /-- Per-process soft resource limits (`RLIMIT_AS`, `RLIMIT_DATA`, `RLIMIT_FSIZE`), defaulting
      to `RLIM_INFINITY` (`none`) matching Linux `INIT_RLIMITS`. -/
  rlimits      : ResourceLimits := {}
  /-- Finite schedule of spurious hardware store-exclusive (`STXR*`/`STLXR*`/`STXP`/`STLXP`)
      failures copied into CPU state at process load time on LL/SC architectures. Defaults to
      `[]` (no spurious failures); whole-binary specifications quantify universally over
      `inputs.init` (leaving `inputs.init.exclFails` unconstrained). -/
  exclFails    : List Bool := []
  /-- Initial per-thread blocked signal mask inherited across `execve(2)` (stripped of
      unblockable `SIGKILL`/`SIGSTOP` by the loader). Defaults to `0#64` (empty mask, enforced by
      `ProcessInit.ValidFor`); specifications modeling race-free startup with signals pre-blocked
      can use `ProcessInit.ValidWithSigMaskFor` and constrain `inputs.init.initSigMask` directly. -/
  initSigMask  : BitVec 64 := 0#64
  deriving Inhabited

/-- Complete system inputs to a Linux ELF64 process, separating caller-supplied / filesystem inputs
    from kernel/environment initialization choices (`init : ProcessInit`). -/
structure ProcessInputs where
  /-- Command-line argument byte strings (`argv[0..argc-1]`, without trailing NULs). -/
  argv   : List (List (BitVec 8)) := [bytesOfString "prog"]
  /-- Environment variable byte strings (`"KEY=VALUE"`, without trailing NULs). -/
  envp   : List (List (BitVec 8)) := []
  /-- Executed filename byte string (`bprm->filename` for `AT_EXECFN`, without trailing NUL). -/
  execfn : List (BitVec 8) := []
  /-- Initial byte contents of file descriptor `0` (`stdin`). -/
  stdin       : List (BitVec 8) := []
  /-- Standard-stream backend kind for `fd = 0` (`stdin`, default `.pipe`). -/
  stdinKind   : StdioKind := .pipe
  /-- Standard-stream backend kind for `fd = 1` (`stdout`, default `.pipe`). -/
  stdoutKind  : StdioKind := .pipe
  /-- Standard-stream backend kind for `fd = 2` (`stderr`, default `.pipe`). -/
  stderrKind  : StdioKind := .pipe
  /-- Terminal window geometry returned by `ioctl(..., TIOCGWINSZ)` on `.tty` stdio descriptors
      (default 24×80). -/
  ttyWinsize  : TtyWinsize := {}
  /-- Terminal settings returned by `ioctl(..., TCGETS)` on `.tty` stdio descriptors
      (default Linux PTY `tty_std_termios`). -/
  ttyTermios  : TtyTermios := {}
  /-- Optional non-negative `fcntl(..., F_GETFL)` status flags for `.tty`/`.regFile` `stdin`
      (`none` defaults to `O_RDONLY | O_LARGEFILE`; `.pipe` always returns `O_RDONLY`). -/
  stdinFlags  : Option (BitVec 31) := none
  /-- Optional non-negative `fcntl(..., F_GETFL)` status flags for `.tty`/`.regFile` `stdout`
      (`none` defaults to `O_WRONLY | O_LARGEFILE`; `.pipe` always returns `O_WRONLY`). -/
  stdoutFlags : Option (BitVec 31) := none
  /-- Optional non-negative `fcntl(..., F_GETFL)` status flags for `.tty`/`.regFile` `stderr`
      (`none` defaults to `O_WRONLY | O_LARGEFILE`; `.pipe` always returns `O_WRONLY`). -/
  stderrFlags : Option (BitVec 31) := none
  /-- Initial regular files `(path, bytes)` present in `FsState.files`. -/
  files  : List (String × List (BitVec 8)) := []
  /-- Initial relative directory paths present in `FsState`. -/
  dirs   : List String := []
  /-- Kernel/hardware/environment process-initialization choices (`auxv`, `stackTop`,
      `stackSize`, `physMemAvail`, `exclFails`). -/
  init   : ProcessInit := {}
  deriving Inhabited

namespace ProcessInputs

/-- Reducible forwarding accessor for `i.init.auxv`. -/
abbrev auxv (i : ProcessInputs) : AuxvConfig := i.init.auxv

/-- Reducible forwarding accessor for `i.init.stackTop`. -/
abbrev stackTop (i : ProcessInputs) : BitVec 64 := i.init.stackTop

/-- Reducible forwarding accessor for `i.init.stackSize`. -/
abbrev stackSize (i : ProcessInputs) : Nat := i.init.stackSize

/-- Reducible forwarding accessor for `i.init.stackLayout`. -/
abbrev stackLayout (i : ProcessInputs) : StackInfoLayout := i.init.stackLayout

/-- Reducible forwarding accessor for `i.init.physMemAvail`. -/
abbrev physMemAvail (i : ProcessInputs) : Nat := i.init.physMemAvail

/-- Reducible forwarding accessor for `i.init.rlimits`. -/
abbrev rlimits (i : ProcessInputs) : ResourceLimits := i.init.rlimits

/-- Reducible forwarding accessor for `i.init.exclFails`. -/
abbrev exclFails (i : ProcessInputs) : List Bool := i.init.exclFails

/-- Reducible forwarding accessor for `i.init.initSigMask`. -/
abbrev initSigMask (i : ProcessInputs) : BitVec 64 := i.init.initSigMask

/-- Construct `ProcessInputs` from `String` arguments/environment and `stdin` bytes. -/
def ofStrings (argv : List String := ["prog"]) (envp : List String := [])
    (stdin : List (BitVec 8) := [])
    (files : List (String × List (BitVec 8)) := []) : ProcessInputs :=
  { argv := argv.map bytesOfString
    envp := envp.map bytesOfString
    stdin := stdin
    files := files }

end ProcessInputs

/-! ## Parsed Static ELF64 Image (`ElfImage`) -/

/-- A validated, statically linked ELF64 executable image (`ET_EXEC`):
    - `entry`: initial program counter (`e_entry`),
    - `phdrVaddr`: virtual address of the ELF program header table in memory (`AT_PHDR`),
    - `phent`: byte size of each program header entry (`e_phentsize = 56`),
    - `phnum`: number of program header entries (`e_phnum`),
    - `segments`: page-aligned, non-overlapping `PT_LOAD` segments in ascending address order,
    - `brkStart`: page-aligned end of the highest `PT_LOAD` segment (`mm->start_brk`),
    - `symbols`: optional `(name, vaddr)` symbol table extracted from the binary. -/
structure ElfImage where
  entry     : BitVec 64
  phdrVaddr : BitVec 64
  phent     : Nat := 56
  phnum     : Nat
  segments  : List Snapshot.Region
  brkStart  : BitVec 64
  symbols   : List (String × BitVec 64) := []
  deriving Inhabited

/-! ## Observable Process Outcome (`ProcessOutcome`) -/

/-- Observable outcome of a terminated process (`exit`, `exit_group`, or fatal signal
    `ExecStatus.Signaled sig`):
    - `exitCode`: exit status (`code` for `.Exited code`; `BitVec.ofNat 64 (128 + sig.toNat)` for
      `.Signaled sig`, matching POSIX shell `$?`),
    - `signal`: `none` on normal `exit`/`exit_group`, or `some sig.toNat` (`some 6` for `SIGABRT`)
      on fatal signal death so specifications can distinguish `abort()` from `exit(134)`,
    - `stdout`: ordered sequence of bytes written to `fd = 1` (`OutputStream.stdout`),
    - `stderr`: ordered sequence of bytes written to `fd = 2` (`OutputStream.stderr`),
    - `fs`: final file-system state (`LinuxOsState.fs`). -/
structure ProcessOutcome where
  exitCode : BitVec 64
  signal   : Option Nat := none
  stdout   : List (BitVec 8)
  stderr   : List (BitVec 8)
  fs       : FsState
  deriving Inhabited

namespace ProcessOutcome

/-- Extract all bytes written to `stream` from an execution `trace`. -/
def traceStreamBytes (stream : OutputStream) (trace : List TraceEvent) : List (BitVec 8) :=
  trace.filterMap fun ev =>
    match ev with
    | .writeByte s b   => if s == stream then some b else none
    | .fileChanged _   => none
    | .readStdinByte _ => none

/-- Project the observable `ProcessOutcome` from an `.Exited code` `LinuxOsState`. -/
def ofOsState (code : BitVec 64) (os : LinuxOsState) : ProcessOutcome :=
  { exitCode := code
    signal   := none
    stdout   := traceStreamBytes .stdout os.trace
    stderr   := traceStreamBytes .stderr os.trace
    fs       := os.fs }

/-- Project the observable `ProcessOutcome` from a `.Signaled sig` `LinuxOsState`, reporting
    shell status `128 + sig.toNat` and `signal := some sig.toNat`. -/
def ofOsSignal (sig : BitVec 7) (os : LinuxOsState) : ProcessOutcome :=
  { exitCode := BitVec.ofNat 64 (128 + sig.toNat)
    signal   := some sig.toNat
    stdout   := traceStreamBytes .stdout os.trace
    stderr   := traceStreamBytes .stderr os.trace
    fs       := os.fs }

/-- Extract `some ProcessOutcome` if `status` is `.Exited` or `.Signaled`, or `none` otherwise. -/
def ofStatusOs? (status : ExecStatus) (os : LinuxOsState) : Option ProcessOutcome :=
  match status with
  | .Exited code  => some (ofOsState code os)
  | .Signaled sig => some (ofOsSignal sig os)
  | _             => none

/-- Look up the final byte contents of regular file `path` in `out.fs`. -/
def fileBytes? (out : ProcessOutcome) (path : String) : Option (List (BitVec 8)) :=
  match out.fs.files path with
  | some (.file bs) => some bs
  | _ => none

end ProcessOutcome

/-- Observable I/O and filesystem prefix of a process that terminated due to out-of-memory
    (`ExecStatus.OutOfMemory`). -/
structure ProcessOomOutcome where
  stdout : List (BitVec 8)
  stderr : List (BitVec 8)
  fs     : FsState
  deriving Inhabited

namespace ProcessOomOutcome

/-- Project the observable `ProcessOomOutcome` from an `.OutOfMemory` `LinuxOsState`. -/
def ofOsState (os : LinuxOsState) : ProcessOomOutcome :=
  { stdout := ProcessOutcome.traceStreamBytes .stdout os.trace
    stderr := ProcessOutcome.traceStreamBytes .stderr os.trace
    fs     := os.fs }

end ProcessOomOutcome

/-- Unified first-class terminal outcome of a Linux process:
    - `.exited out`: normal exit (`SYS_exit` / `SYS_exit_group`) or fatal signal (`ExecStatus.Signaled`),
    - `.oom io`: out-of-memory termination (`ExecStatus.OutOfMemory`) with the observable I/O prefix.
    OOM policies (strict `False`, OOM-tolerant `True`, or prefix-safe predicates on `io`) are
    expressed uniformly as normal postconditions on `TermOutcome`. -/
inductive TermOutcome where
  | exited (out : ProcessOutcome)
  | oom    (io : ProcessOomOutcome)
  deriving Inhabited

end AsmCore.Process
