/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/Refinement.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_Semantics

/-!
# Whole-Binary Behavioral Refinement Specifications (`AsmCore.Process.Refinement`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: ISA-agnostic CompCert-style 5-case observable process behavior
  (`ProcessBehavior`: `terminates`, `reacts`, `diverges`, `oom`, `wrong`), observer projection
  (`ProcessObserver`), single-machine behavioral semantics (`MachineHasBehavior`), and whole-binary
  behavioral refinement (`ProcessRefines`, `ElfRefines`) over `AsmCore.Process.Machine`.
-/

set_option autoImplicit false

@[expose] public section

namespace AsmCore.Process

/-- Auditable observer projection from raw OS `TraceEvent`s and terminated `ProcessOutcome`s to
    externally compared events `Ev` and outcomes `Out`. -/
structure ProcessObserver (Ev Out : Type) where
  event?  : TraceEvent → Option Ev
  outcome : ProcessOutcome → Out

/-- Project an OS `TraceEvent` log to its externally visible `Ev` sequence. -/
def ProcessObserver.projectTrace {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (tr : List TraceEvent) : List Ev :=
  tr.filterMap obs.event?

/-- CompCert-style 5-case observable process behavior under `ProcessObserver Ev Out`:
    - `terminates tr out`: finite run reaching `.Exited` or `.Signaled` with projected trace `tr`
      and projected outcome `out`;
    - `reacts stream`: infinite run emitting the productive infinite event stream `stream`;
    - `diverges tr`: infinite run whose projected trace stabilizes at finite `tr`;
    - `oom tr`: finite run stopping cleanly with `.OutOfMemory` after projected trace `tr`;
    - `wrong tr`: finite run faulting, panicking, halting on unmapped code, or getting stuck after
      projected trace `tr`. -/
inductive ProcessBehavior (Ev Out : Type) where
  | terminates (tr : List Ev) (out : Out)
  | reacts     (stream : Nat → Ev)
  | diverges   (tr : List Ev)
  | oom        (tr : List Ev)
  | wrong      (tr : List Ev)

/-- State `s` is a fault, trap, panic, unmapped-halt, or stuck `.Running` state under `M.Step prog`. -/
def IsWrongMachineState (M : Machine) (prog : M.Program) (s : M.State) : Prop :=
  M.statusOf s = .Halted ∨
  M.statusOf s = .Panicked ∨
  (∃ msg, M.statusOf s = .Exception msg) ∨
  (M.statusOf s = .Running ∧ ¬ ∃ s', M.Step prog s s')

/-- Execution of `prog` on machine `M` from `s0` exhibits observable behavior `beh` under `obs`. -/
def MachineHasBehavior (M : Machine) (prog : M.Program) {Ev Out : Type}
    (obs : ProcessObserver Ev Out) (s0 : M.State) : ProcessBehavior Ev Out → Prop
  | .terminates tr out =>
      ∃ sf rawOut,
        M.Steps prog s0 sf ∧
        ProcessTerminatedOutcome M sf rawOut ∧
        obs.projectTrace (M.osOf sf).trace = tr ∧
        obs.outcome rawOut = out
  | .reacts stream =>
      ∃ run : Nat → M.State,
        run 0 = s0 ∧
        (∀ n, M.Step prog (run n) (run (n + 1))) ∧
        (∀ n, obs.projectTrace (M.osOf (run n)).trace =
          (List.range (obs.projectTrace (M.osOf (run n)).trace).length).map stream) ∧
        (∀ k, ∃ n, k ≤ (obs.projectTrace (M.osOf (run n)).trace).length)
  | .diverges tr =>
      ∃ run : Nat → M.State,
        run 0 = s0 ∧
        (∀ n, M.Step prog (run n) (run (n + 1))) ∧
        (∃ N, ∀ n, N ≤ n → obs.projectTrace (M.osOf (run n)).trace = tr)
  | .oom tr =>
      ∃ sf,
        M.Steps prog s0 sf ∧
        M.statusOf sf = .OutOfMemory ∧
        obs.projectTrace (M.osOf sf).trace = tr
  | .wrong tr =>
      ∃ sf,
        M.Steps prog s0 sf ∧
        IsWrongMachineState M prog sf ∧
        obs.projectTrace (M.osOf sf).trace = tr

/-- Directional state-level refinement (`s0B ⊑ s0A`): whenever the specification `s0A` cannot go
    wrong, every observable behavior of `s0B` (excluding `.wrong` — `s0B` itself never goes wrong)
    is also a valid observable behavior of `s0A`. -/
def ProcessRefines (M : Machine) (prog : M.Program) {Ev Out : Type}
    (obs : ProcessObserver Ev Out) (s0B s0A : M.State) : Prop :=
  (¬ ∃ tr, MachineHasBehavior M prog obs s0A (.wrong tr)) →
  (¬ ∃ tr, MachineHasBehavior M prog obs s0B (.wrong tr)) ∧
  ∀ beh, MachineHasBehavior M prog obs s0B beh → MachineHasBehavior M prog obs s0A beh

/-- Whole-binary behavioral refinement (`elfB ⊑ elfA`) on machine `M`: both binaries parse, and for
    every input satisfying `pre`, both load and satisfy `ProcessRefines M prog obs s0B s0A`. -/
def ElfRefines (M : Machine) (elfB elfA : List (BitVec 8))
    (pre : ProcessInputs → Prop) {Ev Out : Type}
    (obs : ProcessObserver Ev Out)
    (prog : M.Program := M.defaultProg) : Prop :=
  ∃ imgB imgA,
    M.parseElf elfB = .ok imgB ∧
    M.parseElf elfA = .ok imgA ∧
    ∀ inputs, pre inputs →
      ∃ s0B s0A,
        M.loadState imgB inputs = .ok s0B ∧
        M.loadState imgA inputs = .ok s0A ∧
        ProcessRefines M prog obs s0B s0A

end AsmCore.Process

end
