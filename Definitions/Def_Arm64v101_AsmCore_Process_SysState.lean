/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/SysState.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Linux_State
public import Definitions.Def_Arm64v101_AsmCore_Process_Types

/-!
# ISA-Agnostic Multi-Process System State (`AsmCore.Process.SysState`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/linux/sched.h` (`task_struct`: `pid`, `parent`, `exit_state`, `files`, `fs`, `mm`)
  - `include/uapi/linux/wait.h` (`WNOHANG`, wait status encoding)
  - `kernel/exit.c` (`forget_original_parent`, `wait_task_zombie`)
- **Purpose & Key Exports**: Architecture-parameterized multi-process state (`Pid`, `initPid`,
  `waitStatusOf`, `ProcState`, `SysState`) layering additively above single-process shared/thread
  state and the POSIX three-layer `ProcFsState` / `KernelFsState` model (`AsmCore.Linux.Ofd`).
  Existing single-process and multi-threaded `MtState` definitions remain untouched.
- **Modeling Scope**: `SysState` captures the process table (`procs`), shared kernel VFS/OFD/pipe
  state (`kernel`), observable stdio `trace`, `execve` initial parameters (`execInit`), and
  fail-closed system fault latch (`sysFault`). ISA-specific operational semantics (e.g.,
  `Arm64.Trusted.Process.SysSemantics`, including `ForkStateSupported`) fail closed via
  `SysState.setFault (.Exception ...)` on any process state or syscall whose full multi-process
  Linux semantics are outside the modeled subset (such as multi-threaded `fork`, unmodeled FD
  kinds across `fork`, or `madvise` fork-inheritance advice).
-/

@[expose] public section

namespace AsmCore.Process

/-- Process identifier (`pid_t`). The initial process spawned by the top-level `execve` has
    `initPid = 1`. -/
abbrev Pid := Nat

/-- PID of the initial process in a multi-process `SysState`. -/
def initPid : Pid := 1

/-- Linux `wait4` / `waitpid` `WNOHANG` option flag (`0x1`, `include/uapi/linux/wait.h:5`). -/
def WNOHANG_W32 : BitVec 32 := 1#32

/-- Encode a terminated child's `ExecStatus` into a 32-bit Linux `wait4` `wstatus` word
    (`include/uapi/linux/wait.h`, `kernel/exit.c`):
    - `.Exited code` → `(code & 0xff) << 8` (`WIFEXITED`, `WEXITSTATUS = code & 0xff`);
    - `.Signaled sig` → `sig & 0x7f` (`WIFSIGNALED`, `WTERMSIG = sig & 0x7f`). -/
def waitStatusOf : ExecStatus → BitVec 32
  | .Exited code  => ((code &&& 0xff#64).truncate 32) <<< 8
  | .Signaled sig => sig.zeroExtend 32 &&& 0x7f#32
  | _             => 0#32

/-- Single process entry inside a multi-process `SysState`, parameterized by ISA-specific
    process-wide shared state (`ArchShared`, e.g. `Arm64.Process.SharedState`) and per-thread
    CPU/signal state (`ThreadS`, e.g. `Arm64.Process.ThreadState`).
    - `ppid`: parent process ID (`0` for `initPid`, or live/reparented parent PID).
    - `procFs`: per-process `cwd`, `umask`, and 3-layer FD table (`fd → { ofd, cloexec }`).
    - `shared`: per-process virtual address space, `brk`, `icache`, `sigActions`, `rlimits`,
      and `groupExit`.
    - `threads`: threads belonging to this process's thread group.
    - `zombieExit`: `none` while live; `some (.Exited code)` or `some (.Signaled sig)` once the
      process has terminated and released its FDs (`procFs.closeAll`), awaiting parent `wait4`. -/
structure ProcState (ArchShared ThreadS : Type) where
  ppid       : Pid := 0
  procFs     : ProcFsState := ProcFsState.initStdio
  shared     : ArchShared
  threads    : Nat → Option ThreadS
  zombieExit : Option ExecStatus := none

/-- Complete multi-process Linux system configuration parameterized by `(ArchShared, ThreadS)`:
    - `kernel`: shared VFS `FsTree`, open file descriptions `ofds`, anonymous `pipes`, standard
      input buffer `stdin`/`stdinPos`, and observable `trace`.
    - `execInit`: inherited initial environment parameters (`auxv`, stack geometry, `rlimits`,
      `physMemAvail`, `sveVl`) used when `SYS_execve` builds a fresh process address space.
    - `procs`: live and zombie process table indexed by `Pid`.
    - `sysFault`: fail-closed system fault status (`.Halted`, `.Panicked`, `.Exception`, or
      `.OutOfMemory`) propagated immediately if any process faults or hits an unmodeled syscall. -/
structure SysState (ArchShared ThreadS : Type) where
  kernel   : KernelFsState := {}
  trace    : List TraceEvent := []
  execInit : ProcessInit := {}
  procs    : Pid → Option (ProcState ArchShared ThreadS) := fun _ => none
  sysFault : Option ExecStatus := none

namespace SysState

variable {ArchShared ThreadS : Type}

/-- Update or remove process entry `pid` in `ss.procs`. -/
def setProc (ss : SysState ArchShared ThreadS) (pid : Pid)
    (p : Option (ProcState ArchShared ThreadS)) : SysState ArchShared ThreadS :=
  { ss with procs := fun k => if k == pid then p else ss.procs k }

/-- Reparent all children of `exitingPid` to `initPid` (`kernel/exit.c`
    `forget_original_parent`), leaving `exitingPid` itself unchanged. -/
def reparentChildren (ss : SysState ArchShared ThreadS) (exitingPid : Pid) :
    SysState ArchShared ThreadS :=
  if exitingPid == initPid then ss
  else
    { ss with
      procs := fun k =>
        (ss.procs k).map fun p =>
          if p.ppid == exitingPid then { p with ppid := initPid } else p }

/-- Record a system-wide fail-closed fault status (`Halted` / `Panicked` / `Exception` /
    `OutOfMemory`). -/
def setFault (ss : SysState ArchShared ThreadS) (st : ExecStatus) :
    SysState ArchShared ThreadS :=
  { ss with sysFault := some st }

/-- Append byte-level events to the observable system trace (`ss.trace ++ evs`). -/
def appendTrace (ss : SysState ArchShared ThreadS) (evs : List TraceEvent) :
    SysState ArchShared ThreadS :=
  { ss with trace := ss.trace ++ evs }

/-- True iff at least one live (non-zombie) process holds an open file descriptor referencing
    endpoint `end_` of `pipeId`. Derived directly from `ss.procs` so pipe EOF and `SIGPIPE`
    cannot drift from open FD state. -/
def hasLivePipeEnd (ss : SysState ArchShared ThreadS) (pipeId : PipeId) (end_ : PipeEnd) : Prop :=
  ∃ pid proc fd slot ofd,
    ss.procs pid = some proc ∧
    proc.zombieExit = none ∧
    proc.procFs.fds fd = some slot ∧
    ss.kernel.ofds slot.ofd = some ofd ∧
    ofd.kind = .pipeEnd pipeId end_

/-- True iff `cpid` matches `wait4`'s `targetPid` selector (`-1` = any child of `parentPid`,
    positive `p` = exact child `p` of `parentPid`). -/
def waitTargetMatches (parentPid : Pid) (targetPid : BitVec 32) (cpid : Pid)
    (cproc : ProcState ArchShared ThreadS) : Bool :=
  cproc.ppid == parentPid &&
  (targetPid == (-1#32) || (!targetPid.slt 0#32 && targetPid != 0#32 && cpid == targetPid.toNat))

/-- True iff `parentPid` currently has at least one child (live or zombie) matching `targetPid`. -/
def hasMatchingChild (ss : SysState ArchShared ThreadS) (parentPid : Pid)
    (targetPid : BitVec 32) : Prop :=
  ∃ cpid cproc,
    ss.procs cpid = some cproc ∧
    waitTargetMatches parentPid targetPid cpid cproc = true

/-- Top-level system execution status compatible with `AsmCore.Process.Machine.statusOf`:
    - Any fail-closed `sysFault` takes precedence immediately;
    - Otherwise returns the status of `initPid` (`.Running` while `initPid` is live, or its
      terminal `.Exited` / `.Signaled` status once `initPid` exits). -/
def sysStatus (ss : SysState ArchShared ThreadS) : ExecStatus :=
  match ss.sysFault with
  | some st => st
  | none =>
    match ss.procs initPid with
    | some p => p.zombieExit.getD .Running
    | none   => .Halted

/-- Project the kernel-global `trace` and `kernel` (with `initPid`'s `procFs`) into a
    `LinuxOsState` for `AsmCore.Process.Machine.osOf` / `ProcessOutcome`. -/
def toLinuxOsState (ss : SysState ArchShared ThreadS) : LinuxOsState :=
  let initPfs := match ss.procs initPid with
    | some p => p.procFs
    | none   => {}
  { fs    := { proc := initPfs, kernel := ss.kernel }
    trace := ss.trace }

end SysState

end AsmCore.Process
