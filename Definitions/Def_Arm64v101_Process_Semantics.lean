/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/Semantics.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Semantics
public import Definitions.Def_Arm64v101_AsmCore_Process_Refinement
public import Definitions.Def_Arm64v101_Process_Loader
public import Definitions.Def_Arm64v101_Process_Assumptions
public import Definitions.Def_Arm64v101_Process_MtSemantics
public import Definitions.Def_Arm64v101_Syscalls
public import Definitions.Def_Arm64v101_Linux_Effects

/-!
# Unified Multi-Threaded Whole-Binary ELF Process Semantics (`Arm64.Trusted.Process.Semantics`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Defines `Program.pureWithSvc` / `Program.pureMem`, instantiates
  `AsmCore.Process.Machine` **once** for AArch64 Linux (`arm64Machine` over unified `MtState`,
  `MtStepU`, `MtSteps`, `MtStepReaches`, `MtStepsTrace`, and `MtStepReachesTrace` with
  `Arm64.Effect`), and re-exports unified process-level and whole-binary specifications
  (`ProcessTerminated`, `ProcessTerminatedOutcome`, `ProcessExitsWith`, `ProcessExitsWithTrace`,
  `ProcessPartialRunsToOutcome`, `ProcessRunsToOutcome`, `ElfRunsToOutcome`,
  `ElfPartialRunsToOutcome`, `ProcessPartialRunsTo`, `Responsive`, `ProcessRunsTo`, `ElfRunsTo`,
  `ElfPartialRunsTo`, `ElfCorrect`, `ElfSafe`, `ProcessRefines`, `ElfRefines`) with optional
  effect-trace postcondition `tracePost` and every-step property `always` (both defaulting to
  `True`).
- **Single Unified Semantics**: Single-threaded programs and multi-threaded programs run on the
  exact same `arm64Machine` (`MtState` / `MtStep`). Single-threaded runs simply execute thread
  `mainTid` without invoking `SYS_clone`. -/

@[expose] public section

namespace Arm64

/-- `Program` executing supervisor calls via relation `svc`. Passing a minimal bundle (such as
    `Program.stdioCli` or `Program.fileIo`) to `ElfSafe`, `ElfCorrect`, or `ElfRunsTo` excludes
    unused syscall families from the specification's constant closure. -/
def Program.pureWithSvc (svc : Syscall.SyscallRel) (threading : ThreadingMode := .singleThread) : Program :=
  { svc := svc, threading := threading }

/-- `Program` trapping on every supervisor call (`Syscall.none`). -/
def Program.noSyscalls : Program := Program.pureWithSvc Syscall.none

/-- Hook-free `Program` permitting only `write` (`Syscall.stdioWrite`). -/
def Program.stdioWrite : Program := Program.pureWithSvc Syscall.stdioWrite

/-- Hook-free `Program` permitting only `read`, `write`, `exit`, and `exit_group`
    (`Syscall.stdioCli`). -/
def Program.stdioCli : Program := Program.pureWithSvc Syscall.stdioCli

/-- Hook-free `Program` permitting stream/file-descriptor syscalls (`Syscall.fileIo`). -/
def Program.fileIo : Program := Program.pureWithSvc Syscall.fileIo

/-- Hook-free `Program` permitting virtual-memory allocator syscalls (`Syscall.alloc`). -/
def Program.alloc : Program := Program.pureWithSvc Syscall.alloc

/-- Hook-free `Program` permitting virtual-memory allocator syscalls and `SYS_getrandom`
    (`Syscall.allocRand`). -/
def Program.allocRand : Program := Program.pureWithSvc Syscall.allocRand

/-- Default hook-free `Program` running the full modeled Linux syscall table (`Syscall.standard`)
    with native multi-threaded Linux syscalls (`clone`, `futex`, `exit`, `exit_group`, `gettid`,
    `set_tid_address`) enabled. Under `MtStep Program.pureMem`, every instruction is fetched
    directly from executable memory `ms.shared.mem` (`Program.fetchMem`) with zero external hook
    assumptions. -/
abbrev Program.pureMem : Program := Program.pureWithSvc Syscall.standard (threading := .multiThread)

namespace Process

export AsmCore.Process (
  ProcessObserver ProcessBehavior IsWrongMachineState MachineHasBehavior
)

/-- Unified multi-threaded Linux AArch64 instantiation of `AsmCore.Process.Machine` configured
    with fixed CPU hardware profile `cpu`. -/
abbrev arm64MachineFor (cpu : CpuProfile) : AsmCore.Process.Machine where
  State := MtState
  Program := Arm64.Program
  defaultProg := Program.pureMem
  Step := MtStepU
  Steps := MtSteps
  StepReaches := MtStepReaches
  Effect := Arm64.Effect
  StepsTrace := MtStepsTrace
  StepReachesTrace := MtStepReachesTrace
  statusOf := MtState.procStatus
  osOf := MtState.toLinuxOsState
  parseElf := ElfImage.parse
  loadState := fun img inputs => (img.loadState inputs cpu).map MtState.ofSingle
  inputsValid := fun inputs => ProcessInputs.Valid inputs ∧ cpu.AuxvConsistent inputs.init.auxv

/-- Baseline unified multi-threaded Linux AArch64 `AsmCore.Process.Machine` instance
    (`CpuProfile.baseline`: ARMv8.0 with 128-bit SVE VL, 64-byte ZVA/cache granules, and all
    optional ISA extensions disabled).

    **Do not use `arm64Machine` directly in top-level `Spec/Top.lean` contracts**: it pins the
    specification to a single baseline CPU profile rather than every valid hardware configuration.
    Top-level specifications should universally quantify over `cpu : CpuProfile` satisfying
    `cpu.Valid` — either via `Arm64.Process.ElfRunsTo` / `ElfPartialRunsTo` / `ElfCorrect` /
    `ElfSafe` / `ElfRefines` / `ElfSyscallEquiv` (whose default `cpuPre` is `CpuProfile.Valid`),
    or via `∀ cpu : CpuProfile, cpu.Valid → <Stmt>For (Arm64.Process.arm64MachineFor cpu) elf`
    when instantiating an ISA-agnostic `AsmCore.Process.Machine`-parameterized contract, adding
    `cpu.<feat> = true` premises only when the binary genuinely requires an optional ISA
    extension. -/
abbrev arm64Machine : AsmCore.Process.Machine := arm64MachineFor .baseline

/-- State `msf` has terminated normally (`SYS_exit` / `SYS_exit_group` with `signal = none`) or
    by fatal signal (`ExecStatus.Signaled sig` with `exitCode = 128 + sig.toNat` and
    `signal = some sig.toNat`), yielding observable outcome `out`. -/
abbrev ProcessTerminatedOutcome (msf : MtState) (out : ProcessOutcome) : Prop :=
  AsmCore.Process.ProcessTerminatedOutcome arm64Machine msf out

/-- State `msf` has reached a first-class terminal outcome `o` (`.exited out` or `.oom io`). -/
abbrev ProcessTerminated (msf : MtState) (o : TermOutcome) : Prop :=
  AsmCore.Process.ProcessTerminated arm64Machine msf o

/-- Execution of `prog` from initial state `ms0` reaches a terminated state `msf` (`.Exited` or
    `.Signaled`) whose observable outcome (`exitCode`, `signal`, `stdout`, `stderr`, `fs`) is
    `out`. -/
def ProcessExitsWith (prog : Program) (ms0 : MtState) (out : ProcessOutcome) : Prop :=
  ∃ msf,
    MtSteps prog ms0 msf ∧
    ProcessTerminatedOutcome msf out

/-- Trace-recording variant of `ProcessExitsWith`: execution of `prog` from initial state `ms0`
    reaches a terminated state `msf` (`.Exited` or `.Signaled`) whose observable outcome
    (`exitCode`, `signal`, `stdout`, `stderr`, `fs`) is `out` and whose emitted effect trace is
    `tr`. -/
abbrev ProcessExitsWithTrace (prog : Program) (ms0 : MtState) (out : ProcessOutcome)
    (tr : List Effect) : Prop :=
  AsmCore.Process.ProcessExitsWith arm64Machine prog ms0 out tr

/-- Unified partial correctness over first-class `TermOutcome` (`.exited` and `.oom` uniformly). -/
abbrev ProcessPartialRunsToOutcome (prog : Program) (ms0 : MtState)
    (post : TermOutcome → List Effect → Prop) : Prop :=
  AsmCore.Process.ProcessPartialRunsToOutcome arm64Machine prog ms0 post

/-- Responsiveness at `(ms, tr)` (`AsmCore.Process.Responsive`): every request `req` accepted by
    `requestReady ms tr` is handled (`requestHandled ms tr req`) on every execution branch of `prog`
    in finitely many steps. Use as (part of) `always` in `ProcessPartialRunsTo` /
    `ElfPartialRunsTo`. -/
abbrev Responsive (prog : Program) {Request : Type}
    (requestReady : MtState → List Effect → Request → Prop)
    (requestHandled : MtState → List Effect → Request → MtState → List Effect → Prop)
    (ms : MtState) (tr : List Effect) : Prop :=
  AsmCore.Process.Responsive arm64Machine prog requestReady requestHandled ms tr

/-- Unified total correctness over first-class `TermOutcome` (`.exited` and `.oom` uniformly). -/
abbrev ProcessRunsToOutcome (prog : Program) (ms0 : MtState)
    (post : TermOutcome → List Effect → Prop) : Prop :=
  AsmCore.Process.ProcessRunsToOutcome arm64Machine prog ms0 post

/-- Whole-binary total-correctness specification over first-class `TermOutcome`, universally
    quantified over every CPU hardware profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`) and every `inputs` satisfying `pre inputs` with consistent `AT_HWCAP`/
    `AT_HWCAP2` (`cpu.AuxvConsistent inputs.init.auxv`). -/
def ElfRunsToOutcome (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → TermOutcome → List Effect → Prop)
    (prog : Program := Program.pureMem)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            ProcessRunsToOutcome prog (MtState.ofSingle s0) (post inputs)

/-- Whole-binary partial-correctness specification over first-class `TermOutcome`, universally
    quantified over every CPU hardware profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`). -/
def ElfPartialRunsToOutcome (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → TermOutcome → List Effect → Prop)
    (prog : Program := Program.pureMem)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            ProcessPartialRunsToOutcome prog (MtState.ofSingle s0) (post inputs)

/-- Partial correctness (step safety) of the process run of `prog` from initial state `ms0`. -/
abbrev ProcessPartialRunsTo (prog : Program) (ms0 : MtState)
    (post : ProcessOutcome → Prop)
    (oom : MtState → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True)
    (always : MtState → List Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessPartialRunsTo arm64Machine prog ms0 post oom tracePost always

/-- Total correctness (demonic reachability, `MtStepReachesTrace`) of the process run of `prog` from
    initial state `ms0`. -/
abbrev ProcessRunsTo (prog : Program) (ms0 : MtState)
    (post : ProcessOutcome → Prop)
    (oom : MtState → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessRunsTo arm64Machine prog ms0 post oom tracePost

/-- Whole-binary specification over raw AArch64 ELF64 `ET_EXEC` bytes, universally quantified over
    every CPU hardware profile `cpu` satisfying `cpuPre` (default `CpuProfile.Valid`) and every
    `inputs` satisfying `pre inputs` with consistent `AT_HWCAP`/`AT_HWCAP2`
    (`cpu.AuxvConsistent inputs.init.auxv`). Parsing `elfBytes` holds unconditionally outside the
    quantifiers. -/
def ElfRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → MtState → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            ProcessRunsTo prog (MtState.ofSingle s0) (post inputs) (oom inputs) (tracePost inputs)

/-- Whole-binary **partial-correctness** specification over raw AArch64 ELF64 `ET_EXEC` bytes,
    universally quantified over every CPU hardware profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`). -/
def ElfPartialRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → MtState → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (always : ProcessInputs → MtState → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            ProcessPartialRunsTo prog (MtState.ofSingle s0) (post inputs) (oom inputs)
              (tracePost inputs) (always inputs)

/-- Whole-binary functional correctness over raw AArch64 ELF64 `ET_EXEC` bytes across all CPU
    hardware profiles satisfying `cpuPre` (default `CpuProfile.Valid`). -/
abbrev ElfCorrect (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (prog : Program := Program.pureMem)
    (minPhysMem : ProcessInputs → Nat := fun _ => 2 ^ 30)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ElfRunsTo elfBytes
    (fun inputs => inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs)
    (fun inputs out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
    (oom := fun _ _ => False) (prog := prog) (cpuPre := cpuPre)

/-- Whole-binary safety and clean exit over raw AArch64 ELF64 `ET_EXEC` bytes across all CPU
    hardware profiles satisfying `cpuPre` (default `CpuProfile.Valid`). -/
abbrev ElfSafe (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop := ProcessInputs.Valid)
    (prog : Program := Program.pureMem)
    (minPhysMem : ProcessInputs → Nat := fun _ => 2 ^ 30)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ElfCorrect elfBytes pre (fun _ _ => True) (prog := prog) (minPhysMem := minPhysMem)
    (cpuPre := cpuPre)

/-- Directional process-level CompCert-style 5-case refinement (`ms0B ⊑ ms0A`). -/
abbrev ProcessRefines (prog : Program) {Ev Out : Type}
    (obs : ProcessObserver Ev Out) (ms0B ms0A : MtState) : Prop :=
  AsmCore.Process.ProcessRefines arm64Machine prog obs ms0B ms0A

/-- Whole-binary CompCert-style 5-case refinement (`elfB ⊑ elfA`) on unified AArch64 process
    semantics across all CPU hardware profiles satisfying `cpuPre` (default `CpuProfile.Valid`). -/
def ElfRefines (elfB elfA : List (BitVec 8))
    (pre : ProcessInputs → Prop) {Ev Out : Type}
    (obs : ProcessObserver Ev Out)
    (prog : Program := Program.pureMem)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ imgB imgA,
    ElfImage.parse elfB = .ok imgB ∧
    ElfImage.parse elfA = .ok imgA ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0B s0A,
            imgB.loadState inputs cpu = .ok s0B ∧
            imgA.loadState inputs cpu = .ok s0A ∧
            ProcessRefines prog obs (MtState.ofSingle s0B) (MtState.ofSingle s0A)

/-! ## Reactive Open-Environment Specifications (`EnvModel`, Default `EnvModel.quiet`) -/

/-- Open-environment instantiation of `AsmCore.Process.Machine` pairing `arm64MachineFor cpu`
    with reactive environment automaton `env : EnvModel` (`State := MtState × env.EnvState`). -/
abbrev arm64OpenMachineFor (cpu : CpuProfile) (env : AsmCore.EnvModel) : AsmCore.Process.Machine where
  State := MtState × env.EnvState
  Program := Arm64.Program
  defaultProg := Program.pureMem
  Step := fun prog => MtOpenStep prog env
  Steps := fun prog => MtOpenSteps prog env
  StepReaches := fun prog => MtOpenStepReaches prog env
  Effect := Arm64.Effect
  StepsTrace := fun prog => MtOpenStepsTrace prog env
  StepReachesTrace := fun prog => MtOpenStepReachesTrace prog env
  statusOf := fun p => p.1.procStatus
  osOf := fun p => p.1.toLinuxOsState
  parseElf := ElfImage.parse
  loadState := fun img inputs => (img.loadState inputs cpu).map (fun s0 => (MtState.ofSingle s0, env.init))
  inputsValid := fun inputs => ProcessInputs.Valid inputs ∧ cpu.AuxvConsistent inputs.init.auxv

/-- Total correctness (demonic reachability) of `prog` from `ms0` interacting with reactive
    environment `env : EnvModel`. Requires `prog.threading = .multiThread` so reactive signals
    injected by `env` are never silently dropped. Postconditions receive both the observable
    `ProcessOutcome` and the causally ordered external `ioTrace : List ExtEvent`. At `env = .quiet`,
    this is equivalent to `ProcessRunsTo` (zero external injections) for multi-threaded programs. -/
def ProcessRunsToWithEnv (prog : Program) (env : AsmCore.EnvModel) (ms0 : MtState)
    (post : ProcessOutcome → List ExtEvent → Prop)
    (oom : MtState → List ExtEvent → Prop := fun _ _ => False)
    (tracePost : ProcessOutcome → List Effect → List ExtEvent → Prop := fun _ _ _ => True) : Prop :=
  prog.threading = .multiThread ∧
  MtOpenStepReachesTrace prog env (fun p tr =>
    (∃ out, ProcessTerminatedOutcome p.1 out ∧ post out p.1.shared.ioTrace ∧
      tracePost out tr p.1.shared.ioTrace) ∨
    (p.1.procStatus = .OutOfMemory ∧ oom p.1 p.1.shared.ioTrace)) (ms0, env.init) []

/-- Partial correctness (step safety) of `prog` from `ms0` interacting with reactive environment
    `env : EnvModel`. Requires `prog.threading = .multiThread` so reactive signals injected by
    `env` are never silently dropped. `always` is checked at every reachable `(ms, tr, ioTrace)`. -/
def ProcessPartialRunsToWithEnv (prog : Program) (env : AsmCore.EnvModel) (ms0 : MtState)
    (post : ProcessOutcome → List ExtEvent → Prop)
    (oom : MtState → List ExtEvent → Prop := fun _ _ => False)
    (tracePost : ProcessOutcome → List Effect → List ExtEvent → Prop := fun _ _ _ => True)
    (always : MtState → List Effect → List ExtEvent → Prop := fun _ _ _ => True) : Prop :=
  prog.threading = .multiThread ∧
  ∀ p' tr, MtOpenStepsTrace prog env (ms0, env.init) p' tr →
    always p'.1 tr p'.1.shared.ioTrace ∧
    ((∃ out, ProcessTerminatedOutcome p'.1 out ∧ post out p'.1.shared.ioTrace ∧
        tracePost out tr p'.1.shared.ioTrace) ∨
     (p'.1.procStatus = .OutOfMemory ∧ oom p'.1 p'.1.shared.ioTrace) ∨
     (p'.1.procStatus = .Running ∧ ∃ p'', MtOpenStep prog env p' p''))

/-- Whole-binary total-correctness specification over raw AArch64 ELF64 `ET_EXEC` bytes coupled
    with reactive environment `env : EnvModel` (defaulting to `EnvModel.quiet`), universally
    quantified over every valid CPU hardware profile `cpu` (`cpuPre := CpuProfile.Valid`).
    Requires `prog.threading = .multiThread`. -/
def ElfRunsToWithEnv (elfBytes : List (BitVec 8))
    (env : AsmCore.EnvModel := .quiet)
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → List ExtEvent → Prop)
    (oom : ProcessInputs → MtState → List ExtEvent → Prop := fun _ _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → List ExtEvent → Prop := fun _ _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  prog.threading = .multiThread ∧
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            ProcessRunsToWithEnv prog env (MtState.ofSingle s0)
              (post inputs) (oom inputs) (tracePost inputs)

/-- Whole-binary partial-correctness specification over raw AArch64 ELF64 `ET_EXEC` bytes coupled
    with reactive environment `env : EnvModel` (defaulting to `EnvModel.quiet`), universally
    quantified over every valid CPU hardware profile `cpu` (`cpuPre := CpuProfile.Valid`).
    Requires `prog.threading = .multiThread`. -/
def ElfPartialRunsToWithEnv (elfBytes : List (BitVec 8))
    (env : AsmCore.EnvModel := .quiet)
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → List ExtEvent → Prop)
    (oom : ProcessInputs → MtState → List ExtEvent → Prop := fun _ _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → List ExtEvent → Prop := fun _ _ _ _ => True)
    (always : ProcessInputs → MtState → List Effect → List ExtEvent → Prop := fun _ _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  prog.threading = .multiThread ∧
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            ProcessPartialRunsToWithEnv prog env (MtState.ofSingle s0)
              (post inputs) (oom inputs) (tracePost inputs) (always inputs)

end Process

end Arm64
