/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Process/MtSemantics.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_MtState

/-!
# ISA-Agnostic Multi-Threaded Step Closures (`AsmCore.Process.MtSemantics`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Defines the 5 architecture-independent multi-step closures over a
  labeled interleaving small-step relation `step : S → Tid → S → Prop`, process status projection
  `statusOf : S → ExecStatus`, and per-step effect projection `stepEffects : S → Tid → S → List Effect`:
  1. `MtStepU` (unlabeled interleaving step `∃ tid, step ms tid ms'`)
  2. `MtSteps` (reflexive-transitive closure of `MtStepU`)
  3. `MtStepReaches` (demonic total-correctness reachability over `MtStepU`)
  4. `MtStepsTrace` (reflexive-transitive closure of `step` accumulating `stepEffects`)
  5. `MtStepReachesTrace` (demonic reachability over `step` accumulating `stepEffects`).
-/

@[expose] public section

namespace AsmCore.Process

/-- Unlabeled interleaving step (`∃ tid, step ms tid ms'`). -/
def MtStepU {S : Type} (step : S → Tid → S → Prop) (ms ms' : S) : Prop :=
  ∃ tid, step ms tid ms'

/-- Reflexive-transitive closure of `MtStepU step`. -/
inductive MtSteps {S : Type} (step : S → Tid → S → Prop) : S → S → Prop where
  | refl (ms : S) : MtSteps step ms ms
  | step {ms1 ms2 ms3 : S} (h1 : MtStepU step ms1 ms2) (h2 : MtSteps step ms2 ms3) :
      MtSteps step ms1 ms3

/-- Demonic total-correctness reachability over `MtStepU step`. -/
inductive MtStepReaches {S : Type} (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop) (done : S → Prop) : S → Prop where
  | here {ms : S} (hdone : done ms) : MtStepReaches statusOf step done ms
  | step {ms : S}
      (hrun : statusOf ms = .Running)
      (hprog : ∃ ms', MtStepU step ms ms')
      (hnext : ∀ ms', MtStepU step ms ms' → MtStepReaches statusOf step done ms') :
      MtStepReaches statusOf step done ms

/-- Reflexive-transitive closure of labeled `step` accumulating `stepEffects ms1 tid ms2`. -/
inductive MtStepsTrace {S Effect : Type} (step : S → Tid → S → Prop)
    (stepEffects : S → Tid → S → List Effect) : S → S → List Effect → Prop where
  | refl (ms : S) : MtStepsTrace step stepEffects ms ms []
  | step {ms1 ms2 ms3 : S} {tid : Tid} {tr : List Effect}
      (h1 : step ms1 tid ms2)
      (h2 : MtStepsTrace step stepEffects ms2 ms3 tr) :
      MtStepsTrace step stepEffects ms1 ms3 (stepEffects ms1 tid ms2 ++ tr)

/-- Inductive demonic reachability over labeled `step` accumulating the emitted `Effect` trace
    prefix `tr` (`tr ++ stepEffects ms tid ms'` at each step). -/
inductive MtStepReachesTrace {S Effect : Type} (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop) (stepEffects : S → Tid → S → List Effect)
    (done : S → List Effect → Prop) : S → List Effect → Prop where
  | here {ms : S} {tr : List Effect} (hdone : done ms tr) :
      MtStepReachesTrace statusOf step stepEffects done ms tr
  | step {ms : S} {tr : List Effect}
      (hrun : statusOf ms = .Running)
      (hprog : ∃ tid ms', step ms tid ms')
      (hnext : ∀ tid ms', step ms tid ms' →
        MtStepReachesTrace statusOf step stepEffects done ms' (tr ++ stepEffects ms tid ms')) :
      MtStepReachesTrace statusOf step stepEffects done ms tr

/-! ## Open-Environment Reactive Step Closures (`EnvModel`) -/

/-- Coupled open-system small-step transition over `(S × env.EnvState)`:
    - `.internal`: thread `tid` takes an internal `step ms tid ms'`, recording any newly emitted
      external outputs `stepOutputs ms ms'` onto `ioTrace` and folding them through `env.onOutput`;
    - `.external`: when the process is still running, the environment injects an external event
      `ev` permitted by `env.canInject es (ioTraceOf ms) ev es'`, updating `ms` via `envStep`. -/
inductive MtOpenStep {S : Type}
    (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop)
    (envStep : ExtEvent → S → S → Prop)
    (stepOutputs : S → S → List ExtEvent)
    (ioTraceOf : S → List ExtEvent)
    (appendIoTrace : S → List ExtEvent → S)
    (env : EnvModel) :
    (S × env.EnvState) → (S × env.EnvState) → Prop where
  | internal {ms ms' : S} {tid : Tid} {es : env.EnvState}
      (h : step ms tid ms') :
      MtOpenStep statusOf step envStep stepOutputs ioTraceOf appendIoTrace env
        (ms, es)
        (appendIoTrace ms' (stepOutputs ms ms'), env.applyOutputs es (stepOutputs ms ms'))
  | external {ms ms' : S} {es es' : env.EnvState} {ev : ExtEvent}
      (hrun : statusOf ms = .Running)
      (hcan : env.canInject es (ioTraceOf ms) ev es')
      (hinj : envStep ev ms ms') :
      MtOpenStep statusOf step envStep stepOutputs ioTraceOf appendIoTrace env
        (ms, es) (ms', es')

/-- Reflexive-transitive closure of `MtOpenStep`. -/
inductive MtOpenSteps {S : Type}
    (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop)
    (envStep : ExtEvent → S → S → Prop)
    (stepOutputs : S → S → List ExtEvent)
    (ioTraceOf : S → List ExtEvent)
    (appendIoTrace : S → List ExtEvent → S)
    (env : EnvModel) :
    (S × env.EnvState) → (S × env.EnvState) → Prop where
  | refl (p : S × env.EnvState) :
      MtOpenSteps statusOf step envStep stepOutputs ioTraceOf appendIoTrace env p p
  | step {p1 p2 p3 : S × env.EnvState}
      (h1 : MtOpenStep statusOf step envStep stepOutputs ioTraceOf appendIoTrace env p1 p2)
      (h2 : MtOpenSteps statusOf step envStep stepOutputs ioTraceOf appendIoTrace env p2 p3) :
      MtOpenSteps statusOf step envStep stepOutputs ioTraceOf appendIoTrace env p1 p3

/-- Demonic total-correctness reachability over `MtOpenStep`. -/
inductive MtOpenStepReaches {S : Type}
    (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop)
    (envStep : ExtEvent → S → S → Prop)
    (stepOutputs : S → S → List ExtEvent)
    (ioTraceOf : S → List ExtEvent)
    (appendIoTrace : S → List ExtEvent → S)
    (env : EnvModel)
    (done : (S × env.EnvState) → Prop) : (S × env.EnvState) → Prop where
  | here {p : S × env.EnvState} (hdone : done p) :
      MtOpenStepReaches statusOf step envStep stepOutputs ioTraceOf appendIoTrace env done p
  | step {p : S × env.EnvState}
      (hrun : statusOf p.1 = .Running)
      (hprog : ∃ p', MtOpenStep statusOf step envStep stepOutputs ioTraceOf appendIoTrace env p p')
      (hnext : ∀ p', MtOpenStep statusOf step envStep stepOutputs ioTraceOf appendIoTrace env p p' →
        MtOpenStepReaches statusOf step envStep stepOutputs ioTraceOf appendIoTrace env done p') :
      MtOpenStepReaches statusOf step envStep stepOutputs ioTraceOf appendIoTrace env done p

/-- Reflexive-transitive closure of `MtOpenStep` accumulating architectural/syscall `Effect`s
    (internal steps append `stepEffects ms tid ms'`; external environment injections emit `[]`). -/
inductive MtOpenStepsTrace {S Effect : Type}
    (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop)
    (stepEffects : S → Tid → S → List Effect)
    (envStep : ExtEvent → S → S → Prop)
    (stepOutputs : S → S → List ExtEvent)
    (ioTraceOf : S → List ExtEvent)
    (appendIoTrace : S → List ExtEvent → S)
    (env : EnvModel) :
    (S × env.EnvState) → (S × env.EnvState) → List Effect → Prop where
  | refl (p : S × env.EnvState) :
      MtOpenStepsTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env p p []
  | internal {ms1 ms2 : S} {tid : Tid} {es1 : env.EnvState} {p3 : S × env.EnvState} {tr : List Effect}
      (h1 : step ms1 tid ms2)
      (h2 : MtOpenStepsTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env
        (appendIoTrace ms2 (stepOutputs ms1 ms2), env.applyOutputs es1 (stepOutputs ms1 ms2)) p3 tr) :
      MtOpenStepsTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env
        (ms1, es1) p3 (stepEffects ms1 tid ms2 ++ tr)
  | external {ms1 ms2 : S} {es1 es2 : env.EnvState} {ev : ExtEvent} {p3 : S × env.EnvState} {tr : List Effect}
      (hrun : statusOf ms1 = .Running)
      (hcan : env.canInject es1 (ioTraceOf ms1) ev es2)
      (hinj : envStep ev ms1 ms2)
      (h2 : MtOpenStepsTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env
        (ms2, es2) p3 tr) :
      MtOpenStepsTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env
        (ms1, es1) p3 tr

/-- Demonic reachability over `MtOpenStep` accumulating architectural/syscall `Effect` traces. -/
inductive MtOpenStepReachesTrace {S Effect : Type}
    (statusOf : S → ExecStatus)
    (step : S → Tid → S → Prop)
    (stepEffects : S → Tid → S → List Effect)
    (envStep : ExtEvent → S → S → Prop)
    (stepOutputs : S → S → List ExtEvent)
    (ioTraceOf : S → List ExtEvent)
    (appendIoTrace : S → List ExtEvent → S)
    (env : EnvModel)
    (done : (S × env.EnvState) → List Effect → Prop) :
    (S × env.EnvState) → List Effect → Prop where
  | here {p : S × env.EnvState} {tr : List Effect} (hdone : done p tr) :
      MtOpenStepReachesTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env done p tr
  | step {ms : S} {es : env.EnvState} {tr : List Effect}
      (hrun : statusOf ms = .Running)
      (hprog : ∃ p', MtOpenStep statusOf step envStep stepOutputs ioTraceOf appendIoTrace env (ms, es) p')
      (hnext_int : ∀ tid ms', step ms tid ms' →
        MtOpenStepReachesTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env done
          (appendIoTrace ms' (stepOutputs ms ms'), env.applyOutputs es (stepOutputs ms ms'))
          (tr ++ stepEffects ms tid ms'))
      (hnext_ext : ∀ ev es' ms',
        env.canInject es (ioTraceOf ms) ev es' →
        envStep ev ms ms' →
        MtOpenStepReachesTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env done
          (ms', es') tr) :
      MtOpenStepReachesTrace statusOf step stepEffects envStep stepOutputs ioTraceOf appendIoTrace env done (ms, es) tr

end AsmCore.Process
