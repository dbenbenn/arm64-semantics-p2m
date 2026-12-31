/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Linux/Env.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_ExecStatus
public import Definitions.Def_Arm64v101_AsmCore_Linux_State

/-!
# Reactive External Environment Model & Event Alphabet (`AsmCore.Linux.Env`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Defines the ISA-agnostic observable external event alphabet
  (`PipeId`, `ConnId`, `ExtEvent`), reactive environment automaton (`EnvModel`), standard
  environment combinators (`EnvModel.quiet`, `EnvModel.arbitraryTime`, `EnvModel.signalOnce`,
  `EnvModel.signalOnceAfter`, `EnvModel.signalSchedule`), trace-delta projection
  (`ExtEvent.ofTraceDelta`, `ExtEvent.ioTraceStreamBytes`), and monotonic clock helper
  (`Timespec.ofNs`).
- **Soundness Boundary**: An `EnvModel` observes **only** the process's external `ioTrace : List ExtEvent`
  (never private CPU registers, virtual memory, or instruction counts), preserving compiler
  refinement (`ElfRefines`) and separation-logic framing while supporting both quantified
  concrete signal/time schedules and causal reactive triggers.
-/

@[expose] public section

namespace AsmCore

/-- Network connection identifier for external socket send/receive events. -/
abbrev ConnId := Nat

/-- Typed external interaction alphabet crossing the process/environment boundary:
    - Process -> Environment outputs (`outWrite`, `outNetSend`, `outExit`)
    - Environment -> Process asynchronous inputs (`extSignal`, `extStdin`, `extPipeIn`,
      `extNetRecv`, `extTick`). -/
inductive ExtEvent where
  /-- Observable byte chunk written by the process to `stream` (`stdout`, `stderr`, or `fd`). -/
  | outWrite   (stream : OutputStream) (bytes : List (BitVec 8))
  /-- Observable byte chunk sent by the process on network connection `conn`. -/
  | outNetSend (conn : ConnId) (bytes : List (BitVec 8))
  /-- Observable process termination status (`exit` / `exit_group` / fatal signal / OOM). -/
  | outExit    (status : ExecStatus)
  /-- Asynchronous external POSIX signal `sig` (`1..31`), either process-directed
      (`target = none`, queuing into `sharedSigPending`) or thread-directed (`target = some tid`,
      queuing into thread `tid`'s `sigPending`). -/
  | extSignal  (sig : BitVec 32) (target : Option Nat := none)
  /-- Asynchronous external bytes (or EOF) pushed into standard input. -/
  | extStdin   (chunk : List (BitVec 8)) (eof : Bool := false)
  /-- Asynchronous external bytes (or EOF) pushed into kernel pipe `pipe`. -/
  | extPipeIn  (pipe : PipeId) (chunk : List (BitVec 8)) (eof : Bool := false)
  /-- Asynchronous external bytes (or EOF) delivered on network connection `conn`. -/
  | extNetRecv (conn : ConnId) (chunk : List (BitVec 8)) (eof : Bool := false)
  /-- Logical monotonic clock advance by `deltaNs` nanoseconds (`CLOCK_MONOTONIC` / `CLOCK_BOOTTIME`). -/
  | extTick    (deltaNs : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace ExtEvent

/-- Group contiguous `TraceEvent.writeByte` entries targeting the same `OutputStream` into
    `.outWrite` chunks, ignoring non-output trace events (`fileChanged`, `readStdinByte`). -/
def groupWriteBytes : List TraceEvent → Option (OutputStream × List (BitVec 8)) → List ExtEvent
  | [], none => []
  | [], some (s, acc) => [.outWrite s acc.reverse]
  | .writeByte s b :: rest, none =>
      groupWriteBytes rest (some (s, [b]))
  | .writeByte s b :: rest, some (cur, acc) =>
      if s == cur then
        groupWriteBytes rest (some (cur, b :: acc))
      else
        .outWrite cur acc.reverse :: groupWriteBytes rest (some (s, [b]))
  | _ :: rest, cur =>
      groupWriteBytes rest cur

/-- Convert the trace delta emitted by a single internal process step (plus optional new
    whole-process termination status `exit?`) into external output events (`outWrite`, `outExit`). -/
def ofTraceDelta (delta : List TraceEvent) (exit? : Option ExecStatus := none) : List ExtEvent :=
  let writes := groupWriteBytes delta none
  match exit? with
  | some st => writes ++ [.outExit st]
  | none    => writes

/-- Extract all bytes emitted via `.outWrite stream _` in `tr`, in causal order. -/
def ioTraceStreamBytes (stream : OutputStream) (tr : List ExtEvent) : List (BitVec 8) :=
  tr.flatMap fun
    | .outWrite s bs => if s == stream then bs else []
    | _ => []

/-- True iff `needle` is a contiguous sublist of `haystack`. -/
def containsBytes : List (BitVec 8) → List (BitVec 8) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: t, needle =>
      let rec isPrefix : List (BitVec 8) → List (BitVec 8) → Bool
        | _, [] => true
        | [], _ :: _ => false
        | a :: as, b :: bs => a == b && isPrefix as bs
      isPrefix (h :: t) needle || containsBytes t needle

end ExtEvent

/-- Open reactive environment automaton driving external inputs (`ExtEvent`) based solely on its
    own private `EnvState` and the process's observable `ioTrace : List ExtEvent`. -/
structure EnvModel where
  /-- Private internal state of the environment automaton. -/
  EnvState  : Type
  /-- Initial environment state at process start. -/
  init      : EnvState
  /-- Relational permission to inject external event `ev` from environment state `es`
      given observable `ioTrace`, transitioning to `es'`. -/
  canInject : EnvState → List ExtEvent → ExtEvent → EnvState → Prop
  /-- Deterministic update of environment state upon observing process output `ev`. -/
  onOutput  : EnvState → ExtEvent → EnvState := fun es _ => es

namespace EnvModel

/-- Fold a list of observable process outputs through `env.onOutput`. -/
def applyOutputs (env : EnvModel) (es : env.EnvState) (evs : List ExtEvent) : env.EnvState :=
  evs.foldl env.onOutput es

/-- Default closed-world environment: injects zero external signals, ticks, or dynamic inputs.
    All existing closed-world specifications correspond to `EnvModel.quiet`. -/
def quiet : EnvModel where
  EnvState  := Unit
  init      := ()
  canInject := fun _ _ _ _ => False

/-- Unconstrained monotonic-clock environment: permits arbitrary `extTick deltaNs` advances
    without injecting signals or dynamic I/O. -/
def arbitraryTime : EnvModel where
  EnvState  := Unit
  init      := ()
  canInject := fun _ _ ev _ => ∃ d : Nat, ev = .extTick d

/-- Finite-budget environment that may inject `.extSignal sig target` at most once, at any point. -/
def signalOnce (sig : BitVec 32) (target : Option Nat := none) : EnvModel where
  EnvState  := Bool
  init      := false
  canInject := fun sent _ ev sent' =>
    sent = false ∧ ev = .extSignal sig target ∧ sent' = true

/-- Causal finite-budget environment that may inject `.extSignal sig target` at most once,
    strictly after `needle` has been emitted on `stream` in `ioTrace` (for example, sending
    `SIGTERM` only after the server prints a `READY\n` banner). -/
def signalOnceAfter (stream : OutputStream) (needle : List (BitVec 8))
    (sig : BitVec 32) (target : Option Nat := none) : EnvModel where
  EnvState  := Bool
  init      := false
  canInject := fun sent ioTrace ev sent' =>
    sent = false ∧
    ExtEvent.containsBytes (ExtEvent.ioTraceStreamBytes stream ioTrace) needle = true ∧
    ev = .extSignal sig target ∧
    sent' = true

/-- Finite-budget environment injecting a quantified concrete list of `(sig, target)` signals in
    order (at most one per step, never livelocking demonic total-correctness reachability). -/
def signalSchedule (sigs : List (BitVec 32 × Option Nat)) : EnvModel where
  EnvState  := List (BitVec 32 × Option Nat)
  init      := sigs
  canInject := fun rem _ ev rem' =>
    match rem with
    | [] => False
    | (sig, target) :: rest => ev = .extSignal sig target ∧ rem' = rest

end EnvModel

/-- Convert a non-negative nanosecond timestamp into a normalized Linux `Timespec`
    (`tv_sec = ns / 1_000_000_000`, `tv_nsec = ns % 1_000_000_000`). -/
def Timespec.ofNs (ns : Nat) : Timespec where
  sec  := BitVec.ofNat 64 (ns / NSEC_PER_SEC)
  nsec := ⟨ns % NSEC_PER_SEC, Nat.mod_lt ns (by decide)⟩

end AsmCore
