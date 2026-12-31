/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/Semantics.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Types
public import Definitions.Def_Arm64v101_AsmCore_Process_Assumptions
public import Definitions.Def_Arm64v101_AsmCore_Process_Elf64
public import Definitions.Def_Arm64v101_AsmCore_Process_Machine

/-!
# Whole-Binary ELF Process Semantics & Safety/Correctness Specifications (`AsmCore.Process.Semantics`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: ISA-agnostic process-level termination and safety relations
  parameterized by `(M : Machine)` (`ProcessTerminatedOutcome`, `ProcessExitsWith`,
  partial-correctness `ProcessPartialRunsTo` (with every-step property `always`), demonic
  total-correctness `ProcessRunsTo`, per-point server responsiveness `Responsive`) and top-level
  whole-binary specifications (`ElfRunsTo`, `ElfPartialRunsTo`, `ElfCorrect`, `ElfSafe`).
-/

@[expose] public section

namespace AsmCore.Process

/-- State `sf` has terminated normally (`exit` / `exit_group` with `signal = none`) or by fatal
    signal (`ExecStatus.Signaled sig` with `exitCode = 128 + sig.toNat` and
    `signal = some sig.toNat`), yielding observable outcome `out`. -/
def ProcessTerminatedOutcome (M : Machine) (sf : M.State) (out : ProcessOutcome) : Prop :=
  (∃ code, M.statusOf sf = .Exited code ∧ out = ProcessOutcome.ofOsState code (M.osOf sf)) ∨
  (∃ sig, M.statusOf sf = .Signaled sig ∧ out = ProcessOutcome.ofOsSignal sig (M.osOf sf))

/-- State `sf` has reached a first-class terminal outcome `o` (`.Exited`, `.Signaled`, or
    `.OutOfMemory`). -/
def ProcessTerminated (M : Machine) (sf : M.State) (o : TermOutcome) : Prop :=
  (∃ out, ProcessTerminatedOutcome M sf out ∧ o = .exited out) ∨
  (M.statusOf sf = .OutOfMemory ∧ o = .oom (ProcessOomOutcome.ofOsState (M.osOf sf)))

/-- Execution of `prog` from initial state `s0` reaches a terminated state `sf` (`.Exited` or
    `.Signaled`) whose observable outcome (`exitCode`, `signal`, `stdout`, `stderr`, `fs`) is
    `out` and whose emitted effect trace is `tr`. -/
def ProcessExitsWith (M : Machine) (prog : M.Program) (s0 : M.State) (out : ProcessOutcome)
    (tr : List M.Effect) : Prop :=
  ∃ sf,
    M.StepsTrace prog s0 sf tr ∧
    ProcessTerminatedOutcome M sf out

/-- Unified partial correctness (step safety) with first-class `TermOutcome` (treating `.Exited`,
    `.Signaled`, and `.OutOfMemory` uniformly under a single postcondition `post`). -/
def ProcessPartialRunsToOutcome (M : Machine) (prog : M.Program) (s0 : M.State)
    (post : TermOutcome → List M.Effect → Prop) : Prop :=
  ∀ s' tr, M.StepsTrace prog s0 s' tr →
    (∃ o, ProcessTerminated M s' o ∧ post o tr) ∨
    (M.statusOf s' = .Running ∧ ∃ s'', M.Step prog s' s'')

/-- Unified total correctness (demonic reachability) with first-class `TermOutcome` (treating
    `.Exited`, `.Signaled`, and `.OutOfMemory` uniformly under a single postcondition `post`). -/
def ProcessRunsToOutcome (M : Machine) (prog : M.Program) (s0 : M.State)
    (post : TermOutcome → List M.Effect → Prop) : Prop :=
  M.StepReachesTrace prog (fun sf tr =>
    ∃ o, ProcessTerminated M sf o ∧ post o tr) s0 []

/-- Whole-binary total-correctness specification over first-class `TermOutcome` (OOM is handled
    directly by `post inputs (.oom io) tr` with zero separate OOM predicate). -/
def ElfRunsToOutcome (M : Machine) (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → TermOutcome → List M.Effect → Prop)
    (prog : M.Program := M.defaultProg) : Prop :=
  ∃ img,
    M.parseElf elfBytes = .ok img ∧
    ∀ inputs, pre inputs →
      ∃ s0, M.loadState img inputs = .ok s0 ∧
        ProcessRunsToOutcome M prog s0 (post inputs)

/-- Whole-binary partial-correctness specification over first-class `TermOutcome`. -/
def ElfPartialRunsToOutcome (M : Machine) (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → TermOutcome → List M.Effect → Prop)
    (prog : M.Program := M.defaultProg) : Prop :=
  ∃ img,
    M.parseElf elfBytes = .ok img ∧
    ∀ inputs, pre inputs →
      ∃ s0, M.loadState img inputs = .ok s0 ∧
        ProcessPartialRunsToOutcome M prog s0 (post inputs)

/-- Partial correctness (step safety) of the process run of `prog` from initial state `s0`: every
    state `s'` reachable from `s0` under `M.StepsTrace prog` with effect trace `tr` either
    - has terminated (`ProcessTerminatedOutcome M s' out`, `.Exited` or `.Signaled`) with
      `post out` and `tracePost out tr` (default `True`),
    - has stopped with virtual or physical memory exhaustion (`.OutOfMemory`) and satisfies
      `oom s'` (default `False`), or
    - is `.Running` and can take a valid `M.Step prog` transition,
    and in every case satisfies `always s' tr` (default `True`).
    This makes **no termination claim**: a run that never stops satisfies it as long as it never
    gets stuck, so `post`, `oom`, and `tracePost` constrain only the runs that do stop, while
    `always` is checked after every step, including at intermediate states of runs that never stop.
    -/
def ProcessPartialRunsTo (M : Machine) (prog : M.Program) (s0 : M.State)
    (post : ProcessOutcome → Prop)
    (oom : M.State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List M.Effect → Prop := fun _ _ => True)
    (always : M.State → List M.Effect → Prop := fun _ _ => True) : Prop :=
  ∀ s' tr, M.StepsTrace prog s0 s' tr →
    always s' tr ∧
    ((∃ out, ProcessTerminatedOutcome M s' out ∧ post out ∧ tracePost out tr) ∨
     (M.statusOf s' = .OutOfMemory ∧ oom s') ∨
     (M.statusOf s' = .Running ∧ ∃ s'', M.Step prog s' s''))

/-- Total correctness (demonic reachability, `M.StepReachesTrace`) of the process run of `prog`
    from initial state `s0`: every execution branch terminates in finitely many `M.Step prog`
    transitions with accumulated effect trace `tr` at a state `sf` that either has terminated
    (`ProcessTerminatedOutcome M sf out`, `.Exited` or `.Signaled`) with `post out` and
    `tracePost out tr` (default `True`), or has stopped with virtual or physical memory exhaustion
    (`.OutOfMemory`) satisfying `oom sf` (default `False`), without ever faulting, halting on
    unmapped memory, getting stuck, or diverging. -/
def ProcessRunsTo (M : Machine) (prog : M.Program) (s0 : M.State)
    (post : ProcessOutcome → Prop)
    (oom : M.State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List M.Effect → Prop := fun _ _ => True) : Prop :=
  M.StepReachesTrace prog (fun sf tr =>
    (∃ out, ProcessTerminatedOutcome M sf out ∧ post out ∧ tracePost out tr) ∨
    (M.statusOf sf = .OutOfMemory ∧ oom sf)) s0 []

/-- Whole-binary specification over raw ELF64 `ET_EXEC` bytes on machine `M`:
    1. `elfBytes` parses (`M.parseElf`) to a validated static image `img`, unconditionally (even if
       `pre` is unsatisfiable), and
    2. for **every** `inputs : ProcessInputs` satisfying `pre inputs`, loading `img` with `inputs`
       succeeds (`M.loadState img inputs = .ok s0`) and the run of `prog` from `s0` satisfies
       `ProcessRunsTo M prog s0 (post inputs) (oom inputs) (tracePost inputs)`. -/
def ElfRunsTo (M : Machine) (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → M.State → Prop := fun _ _ => False)
    (prog : M.Program := M.defaultProg)
    (tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop := fun _ _ _ => True) : Prop :=
  ∃ img,
    M.parseElf elfBytes = .ok img ∧
    ∀ inputs, pre inputs →
      ∃ s0, M.loadState img inputs = .ok s0 ∧
        ProcessRunsTo M prog s0 (post inputs) (oom inputs) (tracePost inputs)

/-- Whole-binary **partial-correctness** specification: `ElfRunsTo` with `ProcessPartialRunsTo`
    in place of `ProcessRunsTo`. Makes **no termination claim**: it holds vacuously of the outcome
    for runs that diverge, but `always inputs` (default `True`) is checked at every reachable
    state. -/
def ElfPartialRunsTo (M : Machine) (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → M.State → Prop := fun _ _ => False)
    (prog : M.Program := M.defaultProg)
    (tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop := fun _ _ _ => True)
    (always : ProcessInputs → M.State → List M.Effect → Prop := fun _ _ _ => True) : Prop :=
  ∃ img,
    M.parseElf elfBytes = .ok img ∧
    ∀ inputs, pre inputs →
      ∃ s0, M.loadState img inputs = .ok s0 ∧
        ProcessPartialRunsTo M prog s0 (post inputs) (oom inputs) (tracePost inputs)
          (always inputs)

/-- Responsiveness at one point of a run, for servers that need not ever exit: for every request
    `req` with `requestReady s tr req`, every execution branch of `prog` from state `s` with trace
    `tr` reaches, in finitely many `M.Step prog` transitions and without faulting or getting stuck,
    a state `s'` with trace `tr'` satisfying `requestHandled s tr req s' tr'` (demonic
    `M.StepReachesTrace`). Pass it as (part of) `always` to `ProcessPartialRunsTo` /
    `ElfPartialRunsTo` to require that every request arriving at any reachable point is handled.
    `Responsive` does not itself require progress: `requestHandled s tr req` should be false at
    `(s, tr)` (otherwise a zero-step match satisfies it), and any assumption on the environment
    (a cooperative client) is the caller's escape disjunct inside `requestHandled`; it must
    constrain only environment choices and always be satisfiable by some step. -/
def Responsive (M : Machine) (prog : M.Program) {Request : Type}
    (requestReady : M.State → List M.Effect → Request → Prop)
    (requestHandled : M.State → List M.Effect → Request → M.State → List M.Effect → Prop)
    (s : M.State) (tr : List M.Effect) : Prop :=
  ∀ req, requestReady s tr req → M.StepReachesTrace prog (requestHandled s tr req) s tr

/-- Whole-binary functional correctness: `ElfRunsTo` where every run with at least
    `minPhysMem inputs` bytes of initial dynamic physical memory
    (`inputs.init.physMemAvail ≥ minPhysMem inputs`, default `fun _ => 2 ^ 30` = `1 GiB`) exits
    normally with status `0` (`out.exitCode = 0#64 ∧ out.signal = none`), satisfies
    `post inputs out`, and never runs out of memory. -/
abbrev ElfCorrect (M : Machine) (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (prog : M.Program := M.defaultProg)
    (minPhysMem : ProcessInputs → Nat := fun _ => 2 ^ 30) : Prop :=
  ElfRunsTo M elfBytes
    (fun inputs => inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs)
    (fun inputs out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
    (oom := fun _ _ => False) (prog := prog)

/-- Whole-binary safety and clean exit: `ElfCorrect` with a trivial postcondition. -/
abbrev ElfSafe (M : Machine) (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop := M.inputsValid)
    (prog : M.Program := M.defaultProg)
    (minPhysMem : ProcessInputs → Nat := fun _ => 2 ^ 30) : Prop :=
  ElfCorrect M elfBytes pre (fun _ _ => True) (prog := prog) (minPhysMem := minPhysMem)

end AsmCore.Process
