/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/MtState.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_ExecStatus
public import Definitions.Def_Arm64v101_AsmCore_Linux_State
public import Definitions.Def_Arm64v101_AsmCore_Linux_Env

/-!
# ISA-Agnostic Multi-Threaded Process State Plumbing (`AsmCore.Process.MtState`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Shared Linux single-process multi-threaded state primitives reused
  by every ISA backend (`Arm64.Trusted.Process.MtState`, `X86.Trusted.Process.MtState`):
  1. Thread identifiers (`Tid`, `mainTid = 1`).
  2. `SharedLinuxState`: process-wide shared virtual memory (`mem`), the 12 shared `LinuxOsState`
     fields (`brkStart`, `brk`, `fs`, `trace`, `sigActions`, `physMemAvail`, `rlimits`, `totalVm`,
     `dataVm`, `dataSegBytes`, `isStackByte`, `initStackFloor`), and whole-process termination
     status (`groupExit`), with single-thread projection/reconstruction (`ofLinuxOs`, `ofSingle`,
     `procStatus`, `toLinuxOsState`).
  3. Thread-map helpers (`toLinuxOsState`, `noOtherLiveThreads`).
-/

@[expose] public section

namespace AsmCore.Process

/-- Thread identifier within a single process. The initial thread has `mainTid = 1`
    (matching `AsmCore.SIM_TID = 1`). -/
abbrev Tid := Nat

/-- Thread ID of the initial (main) thread created by `execve`. -/
def mainTid : Tid := 1

/-- ISA-agnostic process-wide Linux state shared by all threads in an address space
    (`CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD`). Concrete ISA backends
    extend this structure with architecture-specific shared state (such as `icache` or `cpu`). -/
@[ext]
structure SharedLinuxState where
  mem            : Memory := Mem.empty
  brkStart       : BitVec 64 := 0#64
  brk            : BitVec 64 := 0#64
  fs             : FsState := {}
  trace          : List TraceEvent := []
  sigActions     : BitVec 32 → SigAction := fun _ => {}
  physMemAvail   : Nat := 0
  rlimits        : ResourceLimits := {}
  totalVm        : Nat := 0
  dataVm         : Nat := 0
  dataSegBytes   : Nat := 0
  isStackByte    : BitVec 64 → Bool := fun _ => false
  initStackFloor : Nat := 0
  /-- Whole-process termination status, set by `SYS_exit_group`, fatal signal/fault, OOM,
      or when the final live thread terminates via `SYS_exit`. -/
  groupExit        : Option ExecStatus := none
  /-- Process-wide pending standard POSIX signal bitset (`Linux signal_struct.shared_pending`),
      populated by process-directed external signals (`ExtEvent.extSignal sig none`) and
      deliverable to any runnable thread with `sig` unmasked. -/
  sharedSigPending : BitVec 64 := 0#64
  /-- Optional logical monotonic clock in nanoseconds (`CLOCK_MONOTONIC` / `CLOCK_BOOTTIME`),
      populated and advanced by `ExtEvent.extTick`. When `none` (default under `EnvModel.quiet`),
      `clock_gettime` preserves the unconstrained relational `Timespec` over-approximation. -/
  monoNs           : Option Nat := none
  /-- Causally ordered external interaction trace (`ExtEvent`) recording observable process
      outputs (`outWrite`, `outExit`) and injected external inputs (`extSignal`, `extTick`, ...). -/
  ioTrace          : List ExtEvent := []

instance : Inhabited SharedLinuxState := ⟨{}⟩

namespace SharedLinuxState

/-- Construct a `SharedLinuxState` from `(mem, os, groupExit)`. -/
abbrev ofLinuxOs (mem : Memory) (os : LinuxOsState) (groupExit : Option ExecStatus) :
    SharedLinuxState where
  mem            := mem
  brkStart       := os.brkStart
  brk            := os.brk
  fs             := os.fs
  trace          := os.trace
  sigActions     := os.sigActions
  physMemAvail   := os.physMemAvail
  rlimits        := os.rlimits
  totalVm        := os.totalVm
  dataVm         := os.dataVm
  dataSegBytes   := os.dataSegBytes
  isStackByte    := os.isStackByte
  initStackFloor := os.initStackFloor
  groupExit      := groupExit

/-- Update the `LinuxOsState`-backed fields of `sh` from `(mem, os, groupExit)` while preserving
    process-wide open-environment fields (`sharedSigPending`, `monoNs`, `ioTrace`). -/
abbrev updateFromLinuxOs (sh : SharedLinuxState) (mem : Memory) (os : LinuxOsState)
    (groupExit : Option ExecStatus) : SharedLinuxState where
  mem              := mem
  brkStart         := os.brkStart
  brk              := os.brk
  fs               := os.fs
  trace            := os.trace
  sigActions       := os.sigActions
  physMemAvail     := os.physMemAvail
  rlimits          := os.rlimits
  totalVm          := os.totalVm
  dataVm           := os.dataVm
  dataSegBytes     := os.dataSegBytes
  isStackByte      := os.isStackByte
  initStackFloor   := os.initStackFloor
  groupExit        := groupExit
  sharedSigPending := sh.sharedSigPending
  monoNs           := sh.monoNs
  ioTrace          := sh.ioTrace

/-- Project the process-wide shared Linux state out of single-threaded `(mem, os, status)`. -/
abbrev ofSingle (mem : Memory) (os : LinuxOsState) (status : ExecStatus) : SharedLinuxState :=
  ofLinuxOs mem os (match status with | .Running => none | st => some st)

/-- Process-level execution status compatible with `AsmCore.Process.Machine.statusOf`. -/
abbrev procStatus (sh : SharedLinuxState) : ExecStatus :=
  match sh.groupExit with
  | some st => st
  | none    => .Running

/-- Reconstruct a `LinuxOsState` from `sh` and a thread's per-thread signal fields. -/
abbrev toLinuxOsState (sh : SharedLinuxState) (sigAltStack : SigAltStack)
    (sigMask sigPending : BitVec 64) : LinuxOsState where
  brkStart       := sh.brkStart
  brk            := sh.brk
  fs             := sh.fs
  trace          := sh.trace
  sigActions     := sh.sigActions
  sigAltStack    := sigAltStack
  sigMask        := sigMask
  sigPending     := sigPending
  physMemAvail   := sh.physMemAvail
  rlimits        := sh.rlimits
  totalVm        := sh.totalVm
  dataVm         := sh.dataVm
  dataSegBytes   := sh.dataSegBytes
  isStackByte    := sh.isStackByte
  initStackFloor := sh.initStackFloor

end SharedLinuxState

/-- Reconstruct a `LinuxOsState` for `AsmCore.Process.Machine.osOf` (used by `ProcessOutcome`
    to read `stdout`, `stderr`, `fs`, and `trace` on termination), reading per-thread signal
    state from `mainTid`. -/
abbrev toLinuxOsState {Thread : Type} [Inhabited Thread]
    (sh : SharedLinuxState) (threads : Tid → Option Thread)
    (sigAltStackOf : Thread → SigAltStack)
    (sigMaskOf : Thread → BitVec 64)
    (sigPendingOf : Thread → BitVec 64) : LinuxOsState :=
  let mainTs := (threads mainTid).getD default
  sh.toLinuxOsState (sigAltStackOf mainTs) (sigMaskOf mainTs) (sigPendingOf mainTs)

/-- True iff no thread other than `tid` in `threads` is currently live (`.Running`). -/
abbrev noOtherLiveThreads {Thread : Type} (statusOf : Thread → ExecStatus)
    (threads : Tid → Option Thread) (tid : Tid) : Prop :=
  ∀ t ts, t ≠ tid → threads t = some ts → statusOf ts ≠ .Running

end AsmCore.Process
