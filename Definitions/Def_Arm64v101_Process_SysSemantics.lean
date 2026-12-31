/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/SysSemantics.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_SysState
public import Definitions.Def_Arm64v101_Process_Loader
public import Definitions.Def_Arm64v101_Process_Assumptions
public import Definitions.Def_Arm64v101_Process_MtSemantics
public import Definitions.Def_Arm64v101_Process_Semantics

/-!
# Multi-Process AArch64 Linux Operational Semantics (`Arm64.Trusted.Process.SysSemantics`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/asm-generic/unistd.h` (`__NR_dup = 23`, `__NR_dup3 = 24`, `__NR_pipe2 = 59`,
    `__NR_getppid = 173`, `__NR_clone = 220`, `__NR_execve = 221`, `__NR_wait4 = 260`)
  - `kernel/fork.c` (`kernel_clone`, `copy_process`), `fs/exec.c` (`do_execveat_common`)
  - `kernel/exit.c` (`kernel_wait4`, `forget_original_parent`), `fs/pipe.c` (`do_pipe2`,
    `pipe_read`, `pipe_write`), `fs/file.c` (`ksys_dup`, `ksys_dup3`)
- **Purpose & Key Exports**: Multi-process operational semantics (`Arm64ProcState`, `Arm64SysState`,
  `forkSupportedFdKind`, `ForkFdsSupported`, `ForkStateSupported`, `SysStepCore`, `SysStep`,
  `SysStepU`, `SysSteps`, `SysStepReaches`, `arm64SysMachineFor`, `arm64SysMachine`,
  `SysElfRunsTo`, `SysElfPartialRunsTo`) sharing the unified POSIX three-layer `FsState`
  (`ProcFsState` + `KernelFsState`) and `MtSvcStep` syscall handlers directly with single-process
  and multi-threaded execution.

## Multi-Process & `fork(2)` Modeling Scope

`SysSemantics` intentionally models a small, auditable POSIX process-tree subset (shell/pipeline
`fork` + `execve` + `wait4` + anonymous pipes + shared 3-layer OFDs) and **fails closed**
(`ss.setFault (.Exception "unmodeled ...")`) on process state or syscalls whose full Linux
multi-process semantics are out of scope, rather than silently dropping or mis-modeling kernel
state:

- **Modeled**:
  - `fork()` via `SYS_clone` (`220`) with `flags ∈ {SIGCHLD, 0}` and `child_stack = 0` from a
    strictly single-threaded parent satisfying `ForkStateSupported`: duplicates virtual memory
    (all mapped pages are private COW because `MAP_SHARED` and `madvise` fork-inheritance advice
    fail closed), duplicates `proc.procFs` (sharing Layer-2 `OfdId`s for `.stdio`, `.pipeEnd`,
    `.localFile`, `.localDir`, `.oPath`, `.devUrandom`), clears `clearChildTid` / `exclMon` in
    the child, and permits `-EAGAIN` / `-ENOMEM` failures.
  - `SYS_execve` (`221`) on static AArch64 `ET_EXEC` regular `.file` entries in `ss.kernel.tree`
    from a single-threaded process satisfying `ExecveStateSupported` (closing `FD_CLOEXEC` slots,
    resetting caught signal handlers to `SIG_DFL`, preserving `SIG_IGN` and `sigMask`, failing
    closed on multi-threaded callers, pending signals, symlinks, or opaque files).
  - `SYS_wait4` (`260`) for `targetPid = -1` or `targetPid > 0`, `options ∈ {0, WNOHANG}`,
    `rusage = 0`, plus reparenting orphaned children to `initPid` on exit.
  - `SYS_pipe2` (`59`), blocking/EOF/`SIGPIPE` `read`/`write` and zero-timeout `ppoll` on
    `.pipeEnd`, `dup`/`dup3`, `fcntl`, `close`, `getpid`/`getppid`/`gettid`/`set_tid_address`.
- **Fails closed as unmodeled (`SysState.setFault (.Exception ...)`)**:
  - `fork()` or `execve()` from a multi-threaded parent (`∃ t ≠ tid, proc.threads t ≠ none`).
  - `clone(2)` flags outside `CLONE_THREAD_REQUIRED` or `fork()` (`CLONE_VFORK`, `CLONE_VM`,
    `CLONE_FILES`, `CLONE_FS`, `CLONE_SIGHAND`, `CLONE_PIDFD`, `CLONE_NEW*`, non-zero
    `child_stack`, etc.).
  - `fork()` while holding open `.memfd`, `.socket`, `.eventfd`, `.epoll`, `.custom`, or
    dangling OFDs (`ForkFdsSupported`).
  - `fork()` with pending signals (`ts.sigPending` or `proc.shared.sharedSigPending`), custom
    caught `sigaction` handlers (anything other than `SIG_DFL`/`SIG_IGN`), non-empty
    `sigaltstack`, active signal trampolines (`sigTrampolineDepth > 0`), active reactive
    `EnvModel` state (`monoNs`/`ioTrace`), exiting parent (`groupExit ≠ none`), or pending SVE
    `MOVPRFX` (`ts.sve.pendingMovprfx ≠ none`); `execve()` commit with pending signals or reactive
    `EnvModel` state (`ExecveStateSupported`).
  - `pipe2` with `O_DIRECT` or `O_NOTIFICATION_PIPE`; `write` to a pipe with no readers when
    `SIGPIPE` is caught or masked, or blocking pipe writes exceeding `PIPE_BUF` (`4096`) when the
    buffer lacks space.
  - `madvise` fork-inheritance advice (`MADV_DONTFORK`, `MADV_DOFORK`, `MADV_WIPEONFORK`,
    `MADV_KEEPONFORK`), signal-sending syscalls (`tgkill`/`tkill`, and `kill` which is absent
    from `Syscall.standard`), and non-private `futex` (`FUTEX_PRIVATE_FLAG = 0`) in `SysSvcStep`.
  - `MAP_SHARED` (`mmap`), `flock`/`F_SETLK` (`fcntl`), `rseq`, and process groups/sessions
    already fail closed in `AsmCore`/`Arm64` syscall handlers.
- **Explicit residual scope notes**:
  - `physMemAvail` is tracked per process (`proc.shared.physMemAvail`) rather than globally
    pooled across parent and child; multi-process specs with dynamic allocation should account
    for per-process budgets or use `oom := fun _ _ => True`.
  - `SysStepCore` aligns with `MtStep` on relational `Arm64.execInst` and SVE `MOVPRFX` pairing
    (`exec_svc_movprfx`), and does not model asynchronous signal delivery (`deliver_sig` /
    `rt_sigframe` / `rt_sigreturn`).
-/

@[expose] public section

namespace Arm64.Process

open Arm64 AsmCore AsmCore.Process

/-! ## Linux AArch64 Multi-Process & IPC Syscall Numbers & Constants -/

/-- Linux AArch64 `__NR_dup` (`23`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_DUP : BitVec 64 := 23#64

/-- Linux AArch64 `__NR_dup3` (`24`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_DUP3 : BitVec 64 := 24#64

/-- Linux AArch64 `__NR_pipe2` (`59`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_PIPE2 : BitVec 64 := 59#64

/-- Linux AArch64 `__NR_getppid` (`173`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_GETPPID : BitVec 64 := 173#64

/-- Linux AArch64 `__NR_execve` (`221`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_EXECVE : BitVec 64 := 221#64

/-- Linux AArch64 `__NR_wait4` (`260`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_WAIT4 : BitVec 64 := 260#64

/-- `clone(2)` exit-signal flag `SIGCHLD` (`17`, `include/uapi/asm-generic/signal.h`) for `fork()`. -/
def CLONE_SIGCHLD : BitVec 64 := 17#64

/-- Structural fuel bound on `execve` `argv`/`envp` pointer count (entries above this bound fail
    closed rather than falsely reporting `-E2BIG`). -/
def MAX_EXEC_ARGC : Nat := 256

/-! ## AArch64 Instantiation of `ProcState` & `SysState` -/

/-- AArch64 single-process entry in a multi-process `SysState`. -/
abbrev Arm64ProcState := ProcState SharedState ThreadState

/-- AArch64 multi-process system state. -/
abbrev Arm64SysState := SysState SharedState ThreadState

namespace Arm64ProcState

/-- Project a live `Arm64ProcState` together with `ss`'s kernel-global `KernelFsState` and
    `trace` into a single-process `MtState` for reusing `execThreadPure` and `MtSvcStep` directly
    over the unified three-layer `FsState`. -/
def toMtStateWith (ss : Arm64SysState) (p : Arm64ProcState) : MtState where
  shared  := { p.shared with fs := { proc := p.procFs, kernel := ss.kernel }, trace := ss.trace }
  threads := p.threads

/-- Project a live `Arm64ProcState` into a single-process `MtState` (for pure CPU instructions
    that do not touch `fs` or `trace`). -/
def toMtState (p : Arm64ProcState) : MtState where
  shared  := p.shared
  threads := p.threads

/-- Update a single thread `tid` inside `p`. -/
def setThread (p : Arm64ProcState) (tid : Tid) (ts : ThreadState) : Arm64ProcState :=
  { p with threads := fun t => if t == tid then some ts else p.threads t }

/-- Apply an `MtState` post-state back into `p` (updating `procFs`, `shared`, and `threads`,
    keeping `ppid` and `zombieExit`). -/
def applyMtState (p : Arm64ProcState) (ms' : MtState) : Arm64ProcState :=
  { p with procFs := ms'.shared.fs.proc, shared := ms'.shared, threads := ms'.threads }

end Arm64ProcState

namespace Arm64SysState

/-- Construct the initial 1-process `Arm64SysState` (`initPid = 1`, `ppid = 0`) from `inputs`
    and the loaded single-threaded `Arm64.State`. -/
def ofSingle (inputs : ProcessInputs) (s : Arm64.State) : Arm64SysState :=
  let ms := MtState.ofSingle s
  let initProc : Arm64ProcState := {
    ppid       := 0
    procFs     := s.os.fs.proc
    shared     := ms.shared
    threads    := ms.threads
    zombieExit := match s.status with | .Running => none | st => some st
  }
  { kernel   := s.os.fs.kernel
    trace    := s.os.trace
    execInit := inputs.init
    procs    := fun p => if p == initPid then some initProc else none
    sysFault := match s.status with
      | .Running | .Exited _ | .Signaled _ => none
      | st => some st }

/-- Update thread `tid` of process `pid` in `ss`. -/
def setProcThread (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts' : ThreadState) : Arm64SysState :=
  ss.setProc pid (some (proc.setThread tid ts'))

/-- Apply a process termination status `st` to `pid`:
    - Normal exit (`.Exited`) and fatal signal (`.Signaled`) close all FDs of `pid`, mark `pid`
      as a zombie (`zombieExit := some st`), and reparent any children of `pid` to `initPid`.
    - Model faults (`.Halted`, `.Panicked`, `.Exception`, `.OutOfMemory`) fail closed across the
      whole system via `sysFault`. -/
def terminateProc (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (st : ExecStatus) :
    Arm64SysState :=
  match st with
  | .Exited _ | .Signaled _ =>
    let proc' : Arm64ProcState := {
      proc with
      procFs     := proc.procFs.closeAll
      shared     := { proc.shared with groupExit := some st }
      zombieExit := some st
    }
    (ss.setProc pid (some proc')).reparentChildren pid
  | _ =>
    ss.setFault st

/-- Apply a post-`MtState` update from an instruction or delegated syscall on `(pid, proc)`,
    writing back updated `procFs`, kernel `KernelFsState`, and `trace`, and propagating any
    process exit or model fault cleanly. -/
def applyProcMt (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (ms' : MtState) :
    Arm64SysState :=
  let proc1 := proc.applyMtState ms'
  let ss1 : Arm64SysState := { ss with kernel := ms'.shared.fs.kernel, trace := ms'.shared.trace }
  match ms'.shared.groupExit with
  | none => ss1.setProc pid (some proc1)
  | some st => ss1.terminateProc pid proc1 st

end Arm64SysState

/-! ## Helpers for `execve` & Multi-Process Syscalls -/

/-- Read a NULL-terminated array of user-space C-string pointers (`char *const arr[]`) up to
    `fuel` entries (`fs/exec.c` `copy_strings`). Unreadable pointers return `.errno EFAULT`;
    lazy-free memory or arrays exceeding `fuel` fail closed (`.trap`). -/
def readCStringArrayAux (m : Memory) (ptr : BitVec 64) :
    Nat → List (List (BitVec 8)) → FsResolve (List (List (BitVec 8)))
  | 0, _ => .trap "unmodeled execve argv/envp count exceeds bound"
  | fuel + 1, acc =>
    if !decide (ptr.toNat + 8 ≤ USER_VA_LIMIT) || !m.allPerm (·.r) ptr 8 then
      .errno EFAULT
    else if !m.canRead ptr 8 then
      .trap "execve string pointer array in lazy-free memory"
    else
      let strPtr := m.read64 ptr
      if strPtr == 0#64 then
        .ok acc.reverse
      else
        match readCBytes m strPtr with
        | .ok bs => readCStringArrayAux m (ptr + 8#64) fuel (bs :: acc)
        | .errno e => .errno e
        | .trap msg => .trap msg

/-- Read a NULL-terminated `argv` or `envp` pointer array from user memory. -/
def readCStringArray (m : Memory) (ptr : BitVec 64) (defaultOnNull : List (List (BitVec 8))) :
    FsResolve (List (List (BitVec 8))) :=
  if ptr == 0#64 then .ok defaultOnNull
  else readCStringArrayAux m ptr MAX_EXEC_ARGC []

/-- Resolve an `execve` pathname against `tree` (supporting both absolute paths like `/bin/test`
    from `rootInodeId` and paths relative to `cwd`). Returns `-ENOENT` if missing, `-EACCES` on
    directories, and fails closed on `".."` segments. -/
def resolveExecPath (tree : FsTree) (cwd : InodeId) (rawPath : String) : FsResolve FsEntry :=
  if rawPath.isEmpty then .errno ENOENT
  else if hasDotDot rawPath then .trap "unmodeled '..' in execve path"
  else
    let norm := normalizePath rawPath
    if hasLeadingSlash rawPath then
      if norm.isEmpty then .errno EACCES
      else
        match tree.getEntry norm with
        | none   => .errno ENOENT
        | some e => .ok e
    else
      match tree.pathOf cwd with
      | none => .errno ENOENT
      | some cwdPath =>
        match tree.getEntry (cwdPath ++ norm) with
        | none   => .errno ENOENT
        | some e => .ok e

/-- Reset caught signal handlers to `SIG_DFL` while preserving `SIG_IGN` across `execve`
    (`kernel/signal.c` `flush_signal_handlers`). -/
def flushSignalHandlers (acts : BitVec 32 → SigAction) : BitVec 32 → SigAction :=
  fun sig =>
    let a := acts sig
    if a.handler == SIG_IGN then a else {}

/-! ## Multi-Process Syscall Transition Relations -/

/-- Return `retVal` to thread `(pid, tid)` with `PC += 4` and SVE syscall ABI havoc
    (clearing `pendingMovprfx`). -/
def sysRetVal (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (ret : BitVec 64) (ss' : Arm64SysState) : Prop :=
  ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    ss' = ss.setProcThread pid proc tid
      { ts with regs := ts.regs.write 0#5 ret, pc := ts.pc + 4#64, exclMon := none, sve := sve' }

/-- Run a deterministic `AsmCore` syscall handler (`SyscallAbi → SyscallArgs → Memory → LinuxOsState
    → SyscallResult`) inside `Arm64SysState` with SVE syscall ABI havoc (clearing `pendingMovprfx`). -/
def sysExecDet (fn : SyscallAbi → SyscallArgs → Memory → LinuxOsState → SyscallResult)
    (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid) (ts : ThreadState)
    (ss' : Arm64SysState) : Prop :=
  let ms := proc.toMtStateWith ss
  let s := ms.toThreadSingle ts
  let args : SyscallArgs :=
    { a0 := ts.regs.read 0#5, a1 := ts.regs.read 1#5, a2 := ts.regs.read 2#5,
      a3 := ts.regs.read 3#5, a4 := ts.regs.read 4#5, a5 := ts.regs.read 5#5,
      sp := ts.sp }
  let res := fn arm64Abi args s.mem s.os
  ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    let s1 : Arm64.State := { applySyscallResult s res with sve := sve' }
    let ms' := ms.applyThreadSingle tid ts s1 none true
    ss' = ss.applyProcMt pid proc ms'

/-- Open file description kinds whose sharing semantics across `fork(2)` are faithfully
    modeled by Layer-2 `OfdId` sharing in `Arm64SysState`:
    - `.stdio`: shared standard streams (`stdinPos`, `trace`).
    - `.pipeEnd`: shared anonymous pipe ends (`hasLivePipeEnd` dynamically tracks open readers and
      writers across all live processes).
    - `.localFile`, `.localDir`, `.oPath`: shared VFS file offset and status flags in
      `ss.kernel.ofds`.
    - `.devUrandom`: stateless kernel CSPRNG device.

    All other `FdKind`s (`.memfd`, `.socket`, `.eventfd`, `.epoll`, `.custom`) fail closed on
    `fork(2)` because cross-process shared-memory, socket, eventfd, epoll, and custom-device
    semantics are outside `SysSemantics`'s modeled scope. -/
def forkSupportedFdKind : FdKind → Bool
  | .stdio | .pipeEnd _ _ | .localFile | .localDir | .oPath | .devUrandom => true
  | .memfd | .socket _ | .eventfd _ | .epoll _ | .custom _ => false

/-- Every open descriptor slot in `proc.procFs.fds` points to a live OFD in `ss.kernel.ofds`
    whose `kind` is faithfully modeled across `fork(2)` (`forkSupportedFdKind`). -/
def ForkFdsSupported (ss : Arm64SysState) (proc : Arm64ProcState) : Prop :=
  ∀ fd slot, proc.procFs.fds fd = some slot →
    ∃ ofd, ss.kernel.ofds slot.ofd = some ofd ∧ forkSupportedFdKind ofd.kind = true

/-- Exact precondition under which `SysCloneStep` models `fork(2)` (`clone(SIGCHLD | 0, 0)`).
    If any conjunct fails, `SysCloneStep` fails closed with
    `ss.setFault (.Exception "unmodeled process state across fork")` rather than silently
    dropping or mis-modeling kernel state across `fork(2)`:
    - Strictly single-threaded parent (`∀ t, t ≠ tid → proc.threads t = none`).
    - Non-exiting parent (`proc.shared.groupExit = none`).
    - No undelivered pending signals (`proc.shared.sharedSigPending = 0#64`,
      `ts.sigPending = 0#64`), no custom caught signal handlers (`SIG_DFL` or `SIG_IGN` only),
      empty `sigaltstack` (`ts.sigAltStack = {}`), and not inside a signal trampoline
      (`ts.sigTrampolineDepth = 0`).
    - Closed-world execution (`proc.shared.monoNs = none`, `proc.shared.ioTrace = []`).
    - No pending SVE `MOVPRFX` before `SVC #0` (`ts.sve.pendingMovprfx = none`).
    - Only modeled open file descriptor kinds (`ForkFdsSupported ss proc`). -/
def ForkStateSupported (ss : Arm64SysState) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) : Prop :=
  (∀ t, t ≠ tid → proc.threads t = none) ∧
  proc.shared.groupExit = none ∧
  proc.shared.sharedSigPending = 0#64 ∧
  proc.shared.monoNs = none ∧
  proc.shared.ioTrace = [] ∧
  ts.sigPending = 0#64 ∧
  ts.sigAltStack = {} ∧
  ts.sigTrampolineDepth = 0 ∧
  ts.sve.pendingMovprfx = none ∧
  (∀ sig, (proc.shared.sigActions sig).handler = SIG_DFL ∨
          (proc.shared.sigActions sig).handler = SIG_IGN) ∧
  ForkFdsSupported ss proc

/-- `madvise(2)` advice codes that alter `fork(2)` VMA inheritance (`MADV_DONTFORK`,
    `MADV_DOFORK`, `MADV_WIPEONFORK`, `MADV_KEEPONFORK`). Single-process `execMadvise` treats
    them as no-ops; multi-process `SysSvcStep` fails closed on them because per-VMA fork
    inheritance flags are not tracked in `LinuxVmMeta`. -/
def isMadviseForkAdvice (advice : BitVec 64) : Bool :=
  advice == MADV_DONTFORK || advice == MADV_DOFORK ||
  advice == MADV_WIPEONFORK || advice == MADV_KEEPONFORK

/-- `SYS_clone` (`220`) in multi-process `SysState`:
    - When `CLONE_THREAD_REQUIRED` is set, delegates to `MtCloneStep` on `proc.toMtStateWith ss`.
    - When `flags ∈ {SIGCHLD, 0}` and `childStack = 0` (`fork()`):
      - If `ForkStateSupported ss proc tid ts` holds, either fails with `-EAGAIN`/`-ENOMEM` or
        creates a new child process at a fresh `childPid ∈ [2, PID_MAX_LIMIT)` with `ppid := pid`,
        a copy of `proc.procFs` (sharing all Layer-2 `OfdId`s), a copy of `proc.shared`, and a
        single main thread (`mainTid = 1`) returning `0` in `X0` while the parent receives
        `childPid`.
      - If `¬ ForkStateSupported ss proc tid ts`, fails closed with
        `.Exception "unmodeled process state across fork"`.
    - Any other clone flag combination or non-zero `childStack` fails closed with
      `.Exception "unmodeled clone flags"`. -/
def SysCloneStep (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (ss' : Arm64SysState) : Prop :=
  let flags      := ts.regs.read 0#5
  let childStack := ts.regs.read 1#5
  if (flags &&& CLONE_THREAD_REQUIRED) == CLONE_THREAD_REQUIRED then
    ∃ ms', MtCloneStep (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'
  else if (flags == CLONE_SIGCHLD || flags == 0#64) && childStack == 0#64 then
    (ForkStateSupported ss proc tid ts ∧
      ∃ sveParent' : SveState, sveParent'.vlLen = ts.sve.vlLen ∧ sveParent'.pendingMovprfx = none ∧
        ((∃ err : BitVec 64, (err = -EAGAIN ∨ err = -ENOMEM) ∧
            ss' = ss.setProcThread pid proc tid
              { ts with regs := ts.regs.write 0#5 err, pc := ts.pc + 4#64,
                        exclMon := none, sve := sveParent' }) ∨
         (∃ (childPid : Pid) (childExclFails : List Bool) (sveChild' : SveState),
            childPid ≠ 0 ∧ childPid ≠ initPid ∧ childPid < PID_MAX_LIMIT ∧
            ss.procs childPid = none ∧
            sveChild'.vlLen = ts.sve.vlLen ∧ sveChild'.pendingMovprfx = none ∧
            let parentTs : ThreadState := {
              ts with
              regs := ts.regs.write 0#5 (BitVec.ofNat 64 childPid)
              pc := ts.pc + 4#64
              exclMon := none
              sve := sveParent'
            }
            let childTs : ThreadState := {
              ts with
              regs := ts.regs.write 0#5 0#64
              pc := ts.pc + 4#64
              exclFails := childExclFails
              sve := sveChild'
              exclMon := none
              status := .Running
              sigAltStack := {}
              sigPending := 0#64
              clearChildTid := none
              futexWait := none
              futexBitset := 0xffffffff#32
              sigTrampolineDepth := 0
            }
            let childProc : Arm64ProcState := {
              ppid := pid
              procFs := proc.procFs
              shared := proc.shared
              threads := fun t => if t == mainTid then some childTs else none
              zombieExit := none
            }
            ss' = (ss.setProcThread pid proc tid parentTs).setProc childPid (some childProc)))) ∨
    (¬ ForkStateSupported ss proc tid ts ∧
      ss' = ss.setFault (.Exception "unmodeled process state across fork"))
  else
    ss' = ss.setFault (.Exception "unmodeled clone flags")

/-- Preconditions under which `SysExecveStep` models the `begin_new_exec` commit point of
    `execve(2)` (`fs/exec.c:begin_new_exec`):
    - Strictly single-threaded caller (`∀ t, t ≠ tid → proc.threads t = none`), since `de_thread`
      sibling-thread teardown and `clear_child_tid` futex wakes are outside `SysSemantics`'s scope.
    - No undelivered pending signals (`proc.shared.sharedSigPending = 0#64`, `ts.sigPending = 0#64`),
      since Linux preserves pending signals across `execve(2)`.
    - Closed-world execution (`proc.shared.monoNs = none`, `proc.shared.ioTrace = []`). -/
def ExecveStateSupported (proc : Arm64ProcState) (tid : Tid) (ts : ThreadState) : Prop :=
  (∀ t, t ≠ tid → proc.threads t = none) ∧
  proc.shared.sharedSigPending = 0#64 ∧
  proc.shared.monoNs = none ∧
  proc.shared.ioTrace = [] ∧
  ts.sigPending = 0#64

/-- `SYS_execve` (`221`) (`fs/exec.c:do_execveat_common`):
    - Reads `pathname`, `argv`, and `envp` from `proc.shared.mem`, resolves `pathname` in
      `ss.kernel.tree`, parses the static AArch64 `ET_EXEC` ELF via `ElfImage.parse`, and builds
      a fresh process address space and single main thread via `ElfImage.loadState`.
    - Preserves `pid`, `ppid`, `procFs.cwd`, `procFs.umask`, `sigMask`, and all non-`cloexec`
      descriptors (closing `FD_CLOEXEC` slots via `proc.procFs.closeOnExec`), and resets caught
      signal handlers to `SIG_DFL` (preserving `SIG_IGN`).
    - Fails closed at `begin_new_exec` commit if `¬ ExecveStateSupported proc tid ts`.
    - `[INTENTIONAL_SCOPE]`: `ProcessInputs.files` carries no per-file mode bits, so any regular
      `.file` entry in `ss.kernel.tree` may be executed. -/
def SysExecveStep (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (ss' : Arm64SysState) : Prop :=
  let pathPtr := ts.regs.read 0#5
  let argvPtr := ts.regs.read 1#5
  let envpPtr := ts.regs.read 2#5
  let mem := proc.shared.mem
  match readCString mem pathPtr with
  | .errno e => sysRetVal ss pid proc tid ts (-e) ss'
  | .trap msg => ss' = ss.setFault (.Exception msg)
  | .ok rawPath =>
    match readCStringArray mem argvPtr [[]] with
    | .errno e => sysRetVal ss pid proc tid ts (-e) ss'
    | .trap msg => ss' = ss.setFault (.Exception msg)
    | .ok argv =>
      match readCStringArray mem envpPtr [] with
      | .errno e => sysRetVal ss pid proc tid ts (-e) ss'
      | .trap msg => ss' = ss.setFault (.Exception msg)
      | .ok envp =>
        match resolveExecPath ss.kernel.tree proc.procFs.cwd rawPath with
        | .errno e => sysRetVal ss pid proc tid ts (-e) ss'
        | .trap msg => ss' = ss.setFault (.Exception msg)
        | .ok entry =>
          match entry with
          | .dir => sysRetVal ss pid proc tid ts (-EACCES) ss'
          | .opaqueFile _ => ss' = ss.setFault (.Exception "unmodeled execve on opaque file")
          | .symlink _ | .opaqueSymlink _ =>
            ss' = ss.setFault (.Exception "unmodeled execve on symlink")
          | .file elfBytes =>
            match ElfImage.parse elfBytes with
            | .error _ => sysRetVal ss pid proc tid ts (-ENOEXEC) ss'
            | .ok img =>
              ∃ (randBytes : List (BitVec 8)) (exclFails' : List Bool),
                randBytes.length = 16 ∧
                let childInputs : ProcessInputs := {
                  argv   := argv
                  envp   := envp
                  execfn := bytesOfString rawPath
                  init   := {
                    ss.execInit with
                    auxv := { ss.execInit.auxv with randomBytes := randBytes }
                    exclFails := exclFails'
                  }
                }
                match img.loadState childInputs proc.shared.cpu with
                | .error _ => sysRetVal ss pid proc tid ts (-E2BIG) ss'
                | .ok sNew =>
                  (ExecveStateSupported proc tid ts ∧
                    let msNew := MtState.ofSingle sNew
                    let mainTsNew : ThreadState := {
                      (ThreadState.ofSingle sNew) with
                      sigMask := ts.sigMask
                    }
                    let proc' : Arm64ProcState := {
                      ppid       := proc.ppid
                      procFs     := proc.procFs.closeOnExec
                      shared     := {
                        msNew.shared with
                        sigActions := flushSignalHandlers proc.shared.sigActions
                      }
                      threads    := fun t => if t == mainTid then some mainTsNew else none
                      zombieExit := none
                    }
                    ss' = ss.setProc pid (some proc')) ∨
                  (¬ ExecveStateSupported proc tid ts ∧
                    ss' = ss.setFault (.Exception "unmodeled process state across execve"))

/-- `SYS_wait4` (`260`) (`kernel/exit.c:kernel_wait4`):
    - Supports `targetPid = -1` (any child) and `targetPid > 0` (specific child);
      `options ∈ {0, WNOHANG}`; `rusage = 0`. Other targets/options/rusage fail closed.
    - If a matching zombie child exists, reaps it (writing `waitStatusOf st` to `*wstatusAddr`
      when non-null, removing it from `ss.procs`, returning `childPid`).
    - If no matching child exists at all, returns `-ECHILD`.
    - If a matching child is still live and `WNOHANG` is set, returns `0`.
    - If a matching child is still live and `WNOHANG` is not set, blocks until a matching child
      becomes a zombie. -/
def SysWait4Step (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (ss' : Arm64SysState) : Prop :=
  let targetPid   := (ts.regs.read 0#5).truncate 32
  let wstatusAddr := ts.regs.read 1#5
  let options     := (ts.regs.read 2#5).truncate 32
  let rusageAddr  := ts.regs.read 3#5
  if (targetPid != (-1#32) && (targetPid.slt 0#32 || targetPid == 0#32)) ||
      (options &&& ~~~WNOHANG_W32) != 0#32 || rusageAddr != 0#64 then
    ss' = ss.setFault (.Exception "unmodeled wait4 arguments")
  else
    -- Case 1: a matching zombie child is ready to reap.
    (∃ cpid cproc st,
      ss.procs cpid = some cproc ∧
      SysState.waitTargetMatches pid targetPid cpid cproc = true ∧
      cproc.zombieExit = some st ∧
      if wstatusAddr == 0#64 then
        sysRetVal (ss.setProc cpid none) pid proc tid ts (BitVec.ofNat 64 cpid) ss'
      else if validUserWrite4Addr proc.shared.mem wstatusAddr then
        let ws := waitStatusOf st
        let mem1 := proc.shared.mem.writeBytes wstatusAddr (leBytes32 ws)
        let proc1 : Arm64ProcState := {
          proc with
          shared := { proc.shared with mem := mem1 }
          threads := MtState.invalidateOtherMonitors proc.threads tid proc.shared.mem mem1
        }
        sysRetVal (ss.setProc cpid none) pid proc1 tid ts (BitVec.ofNat 64 cpid) ss'
      else if partialUserWrite4Addr proc.shared.mem wstatusAddr then
        ss' = ss.setFault (.Exception "unmodeled partial-fault wait4 wstatus write")
      else
        sysRetVal ss pid proc tid ts EFAULT_RET ss') ∨
    -- Case 2: no matching child exists at all → `-ECHILD`.
    (¬ ss.hasMatchingChild pid targetPid ∧
      sysRetVal ss pid proc tid ts (-ECHILD) ss') ∨
    -- Case 3: matching child is still live, no matching zombie, and `WNOHANG` → `0`.
    ((options &&& WNOHANG_W32) != 0#32 ∧
      ss.hasMatchingChild pid targetPid ∧
      (∀ cpid cproc, ss.procs cpid = some cproc →
        SysState.waitTargetMatches pid targetPid cpid cproc = true →
        cproc.zombieExit = none) ∧
      sysRetVal ss pid proc tid ts 0#64 ss')

/-- `SYS_pipe2` (`59`) (`fs/pipe.c:do_pipe2`): allocates an anonymous kernel pipe buffer, two
    open file descriptions (`read` and `write`), and two lowest unused FDs `rfd < wfd`, writing
    `[rfd, wfd]` (two 32-bit little-endian ints) to user buffer `pipefd`. -/
def SysPipe2Step (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (ss' : Arm64SysState) : Prop :=
  let pipefdAddr    := ts.regs.read 0#5
  let flags         := (ts.regs.read 1#5).truncate 32
  let knownMask     := O_CLOEXEC_W32 ||| O_NONBLOCK_W32
  let unmodeledMask : BitVec 32 := 0x10000#32 ||| O_EXCL_W32  -- O_DIRECT (arm64) | O_NOTIFICATION_PIPE
  if (flags &&& ~~~(knownMask ||| unmodeledMask)) != 0#32 then
    sysRetVal ss pid proc tid ts (-EINVAL) ss'
  else if (flags &&& unmodeledMask) != 0#32 then
    ss' = ss.setFault (.Exception "unmodeled pipe2 flags")
  else
    let cloexec  := (flags &&& O_CLOEXEC_W32) != 0#32
    let nonblock := (flags &&& O_NONBLOCK_W32) != 0#32
    match proc.procFs.allocFdFrom 0 with
    | none => sysRetVal ss pid proc tid ts (-EMFILE) ss'
    | some rfd =>
      let pfsTmp := proc.procFs.setSlot rfd (some { ofd := 0, cloexec := cloexec })
      match pfsTmp.allocFdFrom 0 with
      | none => sysRetVal ss pid proc tid ts (-EMFILE) ss'
      | some wfd =>
        if !decide (pipefdAddr.toNat + 8 ≤ USER_VA_LIMIT) ||
            !proc.shared.mem.canWrite pipefdAddr 8 then
          if !decide (pipefdAddr.toNat + 8 ≤ USER_VA_LIMIT) ||
              !proc.shared.mem.canWrite pipefdAddr 1 then
            sysRetVal ss pid proc tid ts EFAULT_RET ss'
          else
            ss' = ss.setFault (.Exception "unmodeled partial-fault pipe2 user write")
        else
          let (_pipeId, rOfd, wOfd, kfs1) := ss.kernel.allocPipePair nonblock
          let pfs1 := (proc.procFs.setSlot rfd (some { ofd := rOfd, cloexec := cloexec })).setSlot
            wfd (some { ofd := wOfd, cloexec := cloexec })
          let bytes := leBytes32 (rfd.truncate 32) ++ leBytes32 (wfd.truncate 32)
          let mem1 := proc.shared.mem.writeBytes pipefdAddr bytes
          let proc1 : Arm64ProcState := {
            proc with
            procFs := pfs1
            shared := { proc.shared with mem := mem1 }
            threads := MtState.invalidateOtherMonitors proc.threads tid proc.shared.mem mem1
          }
          sysRetVal { ss with kernel := kfs1 } pid proc1 tid ts 0#64 ss'

/-- Multi-process `read` on a readable anonymous pipe endpoint (`pipe_read`):
    - Drains available bytes from `pipe.buf`;
    - When empty, returns `0` (EOF) if no live process holds the write end, `-EAGAIN` if
      `ofd.nonblock`, or blocks (`False`) while a live writer exists. -/
def SysPipeReadStep (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (pipeId : PipeId) (ofd : OpenFileDesc) (ss' : Arm64SysState) : Prop :=
  let buf   := ts.regs.read 1#5
  let count := ts.regs.read 2#5
  let mem   := proc.shared.mem
  if !ofd.accMode.canRead then
    sysRetVal ss pid proc tid ts (-EBADF) ss'
  else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
    sysRetVal ss pid proc tid ts EFAULT_RET ss'
  else
    let count' := min count.toNat MAX_RW_COUNT
    if count' == 0 then
      sysRetVal ss pid proc tid ts 0#64 ss'
    else
      match ss.kernel.pipes pipeId with
      | none => ss' = ss.setFault (.Exception "dangling pipe id")
      | some pipe =>
        if !pipe.buf.isEmpty then
          let chunk := pipe.buf.take count'
          if mem.canWrite buf chunk.length then
            let mem1 := mem.writeBytes buf chunk
            let kfs1 := ss.kernel.setPipe pipeId (some { pipe with buf := pipe.buf.drop chunk.length })
            let proc1 : Arm64ProcState := {
              proc with
              shared := { proc.shared with mem := mem1 }
              threads := MtState.invalidateOtherMonitors proc.threads tid mem mem1
            }
            sysRetVal { ss with kernel := kfs1 } pid proc1 tid ts (BitVec.ofNat 64 chunk.length) ss'
          else if !mem.canWrite buf 1 then
            sysRetVal ss pid proc tid ts EFAULT_RET ss'
          else
            ss' = ss.setFault (.Exception "unmodeled partial-fault pipe read")
        else
          (¬ ss.hasLivePipeEnd pipeId .write ∧
            sysRetVal ss pid proc tid ts 0#64 ss') ∨
          (ss.hasLivePipeEnd pipeId .write ∧ ofd.nonblock = true ∧
            sysRetVal ss pid proc tid ts (-EAGAIN) ss')

/-- Multi-process `write` on a writable anonymous pipe endpoint (`fs/pipe.c:pipe_write`):
    - Writing `count > 0` with no live readers returns `-EPIPE` if `SIGPIPE = SIG_IGN`, terminates
      the process with `.Signaled 13#7` if `SIGPIPE = SIG_DFL` and unmasked, or fails closed if
      `SIGPIPE` is caught or masked in `ts.sigMask`;
    - When `data.length ≤ space`, writes `data` atomically and returns `data.length`;
    - When `data.length > space`: non-blocking writes return `-EAGAIN` if `space = 0` or
      `data.length ≤ 4096` (`PIPE_BUF`) and otherwise write `data.take space`; blocking writes of
      `≤ 4096` bytes block (`False`) until a reader drains space or closes, and blocking writes
      exceeding `PIPE_BUF` when space is insufficient fail closed rather than issuing a non-POSIX
      short write. -/
def SysPipeWriteStep (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (pipeId : PipeId) (ofd : OpenFileDesc) (ss' : Arm64SysState) : Prop :=
  let buf   := ts.regs.read 1#5
  let count := ts.regs.read 2#5
  let mem   := proc.shared.mem
  if !ofd.accMode.canWrite then
    sysRetVal ss pid proc tid ts (-EBADF) ss'
  else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
    sysRetVal ss pid proc tid ts EFAULT_RET ss'
  else
    let count' := min count.toNat MAX_RW_COUNT
    if !mem.allPerm (·.r) buf count' then
      sysRetVal ss pid proc tid ts EFAULT_RET ss'
    else if !mem.canRead buf count' then
      ss' = ss.setFault (.Exception "write from lazy-free memory")
    else if count' == 0 then
      sysRetVal ss pid proc tid ts 0#64 ss'
    else
      let data := mem.readBytes buf count'
      (¬ ss.hasLivePipeEnd pipeId .read ∧
        if (proc.shared.sigActions LINUX_SIGPIPE).handler == SIG_IGN then
          sysRetVal ss pid proc tid ts (-EPIPE) ss'
        else if (proc.shared.sigActions LINUX_SIGPIPE).handler == SIG_DFL &&
            (ts.sigMask &&& sigMaskBit LINUX_SIGPIPE) == 0#64 then
          ss' = ss.terminateProc pid proc (.Signaled 13#7)
        else
          ss' = ss.setFault (.Exception "unmodeled caught or masked SIGPIPE on pipe write")) ∨
      (ss.hasLivePipeEnd pipeId .read ∧
        match ss.kernel.pipes pipeId with
        | none => ss' = ss.setFault (.Exception "dangling pipe id")
        | some pipe =>
          let space := pipe.capacity - pipe.buf.length
          if data.length ≤ space then
            let kfs1 := ss.kernel.setPipe pipeId (some { pipe with buf := pipe.buf ++ data })
            sysRetVal { ss with kernel := kfs1 } pid proc tid ts (BitVec.ofNat 64 data.length) ss'
          else if ofd.nonblock then
            if space == 0 || data.length ≤ 4096 then
              sysRetVal ss pid proc tid ts (-EAGAIN) ss'
            else
              let chunk := data.take space
              let kfs1 := ss.kernel.setPipe pipeId (some { pipe with buf := pipe.buf ++ chunk })
              sysRetVal { ss with kernel := kfs1 } pid proc tid ts (BitVec.ofNat 64 chunk.length) ss'
          else if data.length ≤ 4096 then
            False
          else
            ss' = ss.setFault (.Exception "unmodeled partial blocking pipe write exceeding PIPE_BUF"))

/-- Relational evaluator for `rem` 8-byte `struct pollfd` entries in a zero-timeout
    standard-descriptor validity probe (`fd < 0`, or `fd ∈ {0, 1, 2}` with `events = 0`), extending
    `AsmCore.evalPpollEntries` with exact Linux `7.3` `fs/pipe.c:pipe_poll` +
    `fs/select.c:do_pollfd` semantics for `.pipeEnd` descriptors (`POLLHUP` on `.read` without live
    writers, `POLLERR` on `.write` without live readers, never `POLLNVAL`). Yields `none` outside
    this subset (including unclosed absent stdio slots). -/
def SysPpollEntriesRel (ss : Arm64SysState) (fs : FsState) (ufds : BitVec 64) :
    Nat → Nat → Memory → Nat → Option (Memory × Nat) → Prop
  | 0, _, m, count, res => res = some (m, count)
  | rem + 1, idx, m, count, res =>
    let entry := ufds + BitVec.ofNat 64 (idx * 8)
    let fd := m.read32 entry
    let events := m.read16 (entry + 4#64)
    if fd.slt 0#32 then
      SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) 0#16) count res
    else if (fd != 0#32 && fd != 1#32 && fd != 2#32) || events != 0#16 then
      res = none
    else
      match fs.fds (fd.zeroExtend 64) with
      | none =>
        if fs.isStdioClosed (fd.zeroExtend 64) then
          SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) POLLNVAL) (count + 1) res
        else
          res = none
      | some desc =>
        match desc.kind with
        | .stdio | .localFile =>
          SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) 0#16) count res
        | .pipeEnd pipeId .read =>
          (ss.hasLivePipeEnd pipeId .write ∧
            SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) 0#16) count res) ∨
          (¬ ss.hasLivePipeEnd pipeId .write ∧
            SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) POLLHUP) (count + 1) res)
        | .pipeEnd pipeId .write =>
          (ss.hasLivePipeEnd pipeId .read ∧
            SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) 0#16) count res) ∨
          (¬ ss.hasLivePipeEnd pipeId .read ∧
            SysPpollEntriesRel ss fs ufds rem (idx + 1) (m.write16 (entry + 6#64) POLLERR) (count + 1) res)
        | _ => res = none

/-- Multi-process `SYS_ppoll` (`73`) when a zero-timeout standard-FD validity probe inspects at
    least one `.pipeEnd` descriptor (`fs/pipe.c:pipe_poll` + `fs/select.c:do_pollfd`). -/
def SysPipePpollStep (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState) (tid : Tid)
    (ts : ThreadState) (ss' : Arm64SysState) : Prop :=
  let mem := proc.shared.mem
  let curFs : FsState := { proc := proc.procFs, kernel := ss.kernel }
  let ufds := ts.regs.read 0#5
  let nfds := (ts.regs.read 1#5 |>.truncate 32).toNat
  ∃ res, SysPpollEntriesRel ss curFs ufds nfds 0 mem 0 res ∧
    match res with
    | none => ss' = ss.setFault (.Exception "unmodeled ppoll on pipe")
    | some (m1, count) =>
      if !allPpollReventsWritable mem ufds nfds then
        if !anyPpollReventsWritable mem ufds nfds then
          sysRetVal ss pid proc tid ts EFAULT_RET ss'
        else
          ss' = ss.setFault (.Exception "unmodeled ppoll partial revents fault")
      else
        let proc1 : Arm64ProcState := {
          proc with
          shared := { proc.shared with mem := m1 }
          threads := MtState.invalidateOtherMonitors proc.threads tid mem m1
        }
        sysRetVal ss pid proc1 tid ts (BitVec.ofNat 64 count) ss'

/-- True when a zero-timeout `ppoll` call inspects at least one open `.pipeEnd` descriptor. -/
def ppollHasPipeFd (fs : FsState) (mem : Memory) (ufds : BitVec 64) (nfds : Nat)
    (tsp sigmask : BitVec 64) : Bool :=
  sigmask == 0#64 &&
  nfds > 0 && nfds ≤ FsState.maxOpenFds &&
  decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) &&
  mem.allPerm (·.r) ufds (nfds * 8) &&
  mem.canRead ufds (nfds * 8) &&
  tsp != 0#64 &&
  decide (tsp.toNat + 16 ≤ 2 ^ 64) &&
  mem.allPerm (·.r) tsp 16 &&
  mem.canRead tsp 16 &&
  mem.read64 tsp == 0#64 && mem.read64 (tsp + 8#64) == 0#64 &&
  (List.range nfds).any fun i =>
    let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
    if fd.slt 0#32 then false
    else
      match fs.fds (fd.zeroExtend 64) with
      | some desc =>
        match desc.kind with
        | .pipeEnd _ _ => true
        | _ => false
      | none => false

/-- Multi-process `SVC #0` transition relation for thread `(pid, tid)` under `prog`:
    - Handles multi-process & IPC syscalls (`clone`, `execve`, `wait4`, `pipe2`, `dup`, `dup3`,
      `getpid`, `getppid`, `gettid`, zero-timeout `ppoll` on `.pipeEnd` descriptors, and
      multi-process blocking/EOF/`SIGPIPE` `read`/`write` on `.pipeEnd` descriptors) natively on
      `Arm64SysState`;
    - Delegates **all** other Linux syscalls (including `openat`, `close`, `fcntl`, `ioctl`,
      `fstat`, `lseek`, non-pipe `ppoll`/`read`/`write`, `brk`, `mmap`, signals, `exit`,
      `exit_group`, etc.) directly to `MtSvcStep` over the unified three-layer `FsState`. -/
def SysSvcStep (prog : Arm64.Program) (ss : Arm64SysState) (pid : Pid) (proc : Arm64ProcState)
    (tid : Tid) (ts : ThreadState) (ss' : Arm64SysState) : Prop :=
  let nr := ts.regs.read 8#5
  if nr == SYS_CLONE then
    SysCloneStep ss pid proc tid ts ss'
  else if nr == SYS_EXECVE then
    SysExecveStep ss pid proc tid ts ss'
  else if nr == SYS_WAIT4 then
    SysWait4Step ss pid proc tid ts ss'
  else if nr == SYS_PIPE2 then
    SysPipe2Step ss pid proc tid ts ss'
  else if nr == SYS_DUP then
    sysExecDet AsmCore.execDup ss pid proc tid ts ss'
  else if nr == SYS_DUP3 then
    sysExecDet AsmCore.execDup3 ss pid proc tid ts ss'
  else if nr == SYS_GETPID then
    sysRetVal ss pid proc tid ts (BitVec.ofNat 64 pid) ss'
  else if nr == SYS_GETPPID then
    sysRetVal ss pid proc tid ts (BitVec.ofNat 64 proc.ppid) ss'
  else if nr == SYS_GETTID then
    let tidRet := if tid == mainTid then pid else tid
    sysRetVal ss pid proc tid ts (BitVec.ofNat 64 tidRet) ss'
  else if nr == SYS_PPOLL then
    let curFs : FsState := { proc := proc.procFs, kernel := ss.kernel }
    let ufds := ts.regs.read 0#5
    let nfds := (ts.regs.read 1#5 |>.truncate 32).toNat
    let tsp := ts.regs.read 2#5
    let sigmask := ts.regs.read 3#5
    if ppollHasPipeFd curFs proc.shared.mem ufds nfds tsp sigmask then
      SysPipePpollStep ss pid proc tid ts ss'
    else
      ∃ ms', MtSvcStep prog (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'
  else if nr == SYS_READ then
    let curFs : FsState := { proc := proc.procFs, kernel := ss.kernel }
    match curFs.lookupFdSlot ((ts.regs.read 0#5).truncate 32) with
    | .ok (_, _, ofd) =>
      match ofd.kind with
      | .pipeEnd pipeId .read => SysPipeReadStep ss pid proc tid ts pipeId ofd ss'
      | _ => ∃ ms', MtSvcStep prog (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'
    | _ => ∃ ms', MtSvcStep prog (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'
  else if nr == SYS_WRITE then
    let curFs : FsState := { proc := proc.procFs, kernel := ss.kernel }
    match curFs.lookupFdSlot ((ts.regs.read 0#5).truncate 32) with
    | .ok (_, _, ofd) =>
      match ofd.kind with
      | .pipeEnd pipeId .write => SysPipeWriteStep ss pid proc tid ts pipeId ofd ss'
      | _ => ∃ ms', MtSvcStep prog (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'
    | _ => ∃ ms', MtSvcStep prog (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'
  else if nr == SYS_SET_TID_ADDRESS then
    let tidptr := ts.regs.read 0#5
    let tidRet := if tid == mainTid then pid else tid
    ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ss' = ss.setProcThread pid proc tid
        { ts with
          regs := ts.regs.write 0#5 (BitVec.ofNat 64 tidRet)
          pc := ts.pc + 4#64
          clearChildTid := some tidptr
          exclMon := none
          sve := sve' }
  else if nr == SYS_MADVISE &&
      isMadviseForkAdvice ((ts.regs.read 2#5).truncate 32 |>.signExtend 64) then
    ss' = ss.setFault (.Exception "unmodeled madvise fork-inheritance advice in multi-process semantics")
  else if nr == SYS_TGKILL || nr == SYS_TKILL then
    ss' = ss.setFault (.Exception "unmodeled signal-sending syscall in multi-process semantics")
  else if nr == SYS_FUTEX &&
      (((ts.regs.read 1#5).truncate 32) &&& FUTEX_PRIVATE_FLAG) == 0#32 then
    ss' = ss.setFault (.Exception "unmodeled non-private futex in multi-process semantics")
  else
    ∃ ms', MtSvcStep prog (proc.toMtStateWith ss) tid ts ms' ∧ ss' = ss.applyProcMt pid proc ms'

/-! ## Multi-Process Interleaving Operational Semantics (`SysStep`, `arm64SysMachine`) -/

/-- Non-stutter labeled multi-process small-step transition `SysStepCore prog ss pid tid ss'`:
    the system is still `.Running`, process `pid` is live (`zombieExit = none`), and thread `tid`
    executes one atomic step. Blocking syscalls (`wait4`, empty-pipe `read`, full-pipe `write`)
    have no `SysStepCore` transition until their wakeup condition holds, so waiting processes
    cannot starve runnable peers under demonic scheduling. -/
inductive SysStepCore (prog : Arm64.Program) : Arm64SysState → Pid → Tid → Arm64SysState → Prop where
  /-- Execute one non-`SVC #0` instruction fetched from `proc`'s executable memory via
      `Arm64.execInst` (`ExecResult.Rel`, enforcing SVE `MOVPRFX` pairing and relational
      nondeterminism identically to `MtStep.exec`). -/
  | exec {ss : Arm64SysState} {pid : Pid} {proc : Arm64ProcState} {tid : Tid}
      {ts : ThreadState} {inst : Instr} {s' : Arm64.State}
      (h_sys : ss.sysStatus = .Running)
      (h_proc : ss.procs pid = some proc)
      (h_live : proc.zombieExit = none)
      (h_tid : proc.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState ((proc.toMtStateWith ss).toThreadSingle ts) = some inst)
      (h_not_svc : inst ≠ .system false 0#16)
      (h_exec : (execInst inst ((proc.toMtStateWith ss).toThreadSingle ts)).Rel s') :
      SysStepCore prog ss pid tid
        (ss.applyProcMt pid proc (applyThreadExec (proc.toMtStateWith ss) tid ts inst s'))
  /-- Execute one supervisor call `SVC #0` on thread `(pid, tid)` when no `MOVPRFX` is pending. -/
  | exec_svc {ss ss' : Arm64SysState} {pid : Pid} {proc : Arm64ProcState} {tid : Tid}
      {ts : ThreadState}
      (h_sys : ss.sysStatus = .Running)
      (h_proc : ss.procs pid = some proc)
      (h_live : proc.zombieExit = none)
      (h_tid : proc.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState ((proc.toMtStateWith ss).toThreadSingle ts) = some (.system false 0#16))
      (h_no_mp : ts.sve.pendingMovprfx = none)
      (h_svc : SysSvcStep prog ss pid proc tid ts ss') :
      SysStepCore prog ss pid tid ss'
  /-- Fail closed if `SVC #0` immediately follows an SVE `MOVPRFX` on thread `(pid, tid)`. -/
  | exec_svc_movprfx {ss : Arm64SysState} {pid : Pid} {proc : Arm64ProcState} {tid : Tid}
      {ts : ThreadState}
      (h_sys : ss.sysStatus = .Running)
      (h_proc : ss.procs pid = some proc)
      (h_live : proc.zombieExit = none)
      (h_tid : proc.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState ((proc.toMtStateWith ss).toThreadSingle ts) = some (.system false 0#16))
      (h_mp : ts.sve.pendingMovprfx.isSome = true) :
      SysStepCore prog ss pid tid (ss.setFault (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"))
  /-- Fail closed when a runnable thread fetches an unmapped/non-exec/unsynced/undecodable PC. -/
  | halt_unmapped {ss : Arm64SysState} {pid : Pid} {proc : Arm64ProcState} {tid : Tid}
      {ts : ThreadState}
      (h_sys : ss.sysStatus = .Running)
      (h_proc : ss.procs pid = some proc)
      (h_live : proc.zombieExit = none)
      (h_tid : proc.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState ((proc.toMtStateWith ss).toThreadSingle ts) = none) :
      SysStepCore prog ss pid tid (ss.setFault .Halted)
  /-- Spurious `FUTEX_WAIT` wakeup on a futex-blocked thread inside `pid`. -/
  | futex_spurious_wake {ss : Arm64SysState} {pid : Pid} {proc : Arm64ProcState} {tid : Tid}
      {ts : ThreadState} {uaddr : BitVec 64} {sve' : SveState}
      (h_sys : ss.sysStatus = .Running)
      (h_proc : ss.procs pid = some proc)
      (h_live : proc.zombieExit = none)
      (h_tid : proc.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_wait : ts.futexWait = some uaddr)
      (h_sve : sve'.vlLen = ts.sve.vlLen)
      (h_sve_mp : sve'.pendingMovprfx = none) :
      SysStepCore prog ss pid tid (ss.setProcThread pid proc tid { ts with
        regs := ts.regs.write 0#5 0#64
        pc := ts.pc + 4#64
        futexWait := none
        exclMon := none
        sve := sve' })

/-- Complete labeled multi-process transition `SysStep prog ss pid tid ss'`:
    either a real `SysStepCore` progress step, or a system-wide `deadlock_stutter` when `ss` is
    `.Running` and no process/thread anywhere in `ss` has a `SysStepCore` step. -/
inductive SysStep (prog : Arm64.Program) : Arm64SysState → Pid → Tid → Arm64SysState → Prop where
  | core {ss ss' : Arm64SysState} {pid : Pid} {tid : Tid}
      (h : SysStepCore prog ss pid tid ss') :
      SysStep prog ss pid tid ss'
  | deadlock_stutter {ss : Arm64SysState}
      (h_sys : ss.sysStatus = .Running)
      (h_stuck : ∀ pid tid ss', ¬ SysStepCore prog ss pid tid ss') :
      SysStep prog ss initPid mainTid ss

/-- Unlabeled multi-process transition (`∃ pid tid, SysStep prog ss pid tid ss'`). -/
def SysStepU (prog : Arm64.Program) (ss ss' : Arm64SysState) : Prop :=
  ∃ pid tid, SysStep prog ss pid tid ss'

/-- Reflexive-transitive closure of `SysStepU`. -/
inductive SysSteps (prog : Arm64.Program) : Arm64SysState → Arm64SysState → Prop where
  | refl (ss : Arm64SysState) : SysSteps prog ss ss
  | step {ss1 ss2 ss3 : Arm64SysState} (h1 : SysStepU prog ss1 ss2) (h2 : SysSteps prog ss2 ss3) :
      SysSteps prog ss1 ss3

/-- Demonic total-correctness reachability over `SysStepU`. -/
inductive SysStepReaches (prog : Arm64.Program) (done : Arm64SysState → Prop) :
    Arm64SysState → Prop where
  | here {ss : Arm64SysState} (hdone : done ss) : SysStepReaches prog done ss
  | step {ss : Arm64SysState}
      (hrun : ss.sysStatus = .Running)
      (hprog : ∃ ss', SysStepU prog ss ss')
      (hnext : ∀ ss', SysStepU prog ss ss' → SysStepReaches prog done ss') :
      SysStepReaches prog done ss

/-- Multi-process Linux AArch64 instantiation of `AsmCore.Process.Machine` over `Arm64SysState`
    and the unified POSIX three-layer open file description model, configured with fixed CPU
    hardware profile `cpu`. -/
abbrev arm64SysMachineFor (cpu : CpuProfile) : AsmCore.Process.Machine where
  State := Arm64SysState
  Program := Arm64.Program
  defaultProg := Program.pureMem
  Step := SysStepU
  Steps := SysSteps
  StepReaches := SysStepReaches
  statusOf := SysState.sysStatus
  osOf := SysState.toLinuxOsState
  parseElf := ElfImage.parse
  loadState := fun img inputs => (img.loadState inputs cpu).map (Arm64SysState.ofSingle inputs)
  inputsValid := fun inputs => ProcessInputs.Valid inputs ∧ cpu.AuxvConsistent inputs.init.auxv

/-- Baseline multi-process Linux AArch64 `AsmCore.Process.Machine` instance
    (`CpuProfile.baseline`). -/
abbrev arm64SysMachine : AsmCore.Process.Machine := arm64SysMachineFor .baseline

/-- Multi-process whole-binary total-correctness specification over `Arm64SysState`, universally
    quantified over every CPU hardware profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`) and every `inputs` satisfying `pre inputs` with consistent `AT_HWCAP`/
    `AT_HWCAP2` (`cpu.AuxvConsistent inputs.init.auxv`). -/
def SysElfRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → Arm64SysState → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            AsmCore.Process.ProcessRunsTo (arm64SysMachineFor cpu) prog
              (Arm64SysState.ofSingle inputs s0) (post inputs) (oom inputs)

/-- Multi-process whole-binary partial-correctness specification over `Arm64SysState`, universally
    quantified over every CPU hardware profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`). -/
def SysElfPartialRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → Arm64SysState → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (always : ProcessInputs → Arm64SysState → List Unit → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            AsmCore.Process.ProcessPartialRunsTo (arm64SysMachineFor cpu) prog
              (Arm64SysState.ofSingle inputs s0) (post inputs) (oom inputs)
              (fun _ _ => True) (always inputs)

end Arm64.Process
