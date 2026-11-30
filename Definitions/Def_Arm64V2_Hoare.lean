/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.Def_Arm64V2_Semantics
public import Definitions.Def_Arm64_Spec_Hoare
public import Definitions.Def_Arm64_Spec_Placed

/-!
# `Arm64.V2` judgments

v1's execution judgments (`Arm64.subroutine_ok` and the rest, `Def_Arm64_Spec_Hoare`;
`Arm64.Obj.PlacedLib.subroutineOk`, `Def_Arm64_Spec_Placed`) restated over `Arm64.V2.Step E cpu`.
Each definition is v1's word for word, with `Steps prog`/`StepsUntil prog` replaced by
`Steps E cpu prog`/`StepsUntil E cpu prog`. What they are built from is reused from v1 unchanged:
`Spec`, `SubroutineOutcome`, `AapcsEntry`, `Returned`, `CallingConventionPreserved`,
`Program.CodeLoaded`, `HookOk`, `HookSat`, `ToBaseSpec`, `PlacedLib`, `Placement`, `Placeable`.
-/

@[expose] public section

namespace Arm64.V2

/-- Total-correctness reachability to `stop`, as `Arm64.reaches_stop`. -/
def reaches_stop (E : Ext) (cpu : Cpu) (prog : Program) (stop : State → Prop) (s0 : State)
    (Q : State → Prop) : Prop :=
  prog.CodeLoaded s0.mem →
    ∃ sf, StepsUntil E cpu prog stop s0 sf ∧ stop sf ∧ Q sf

/-- Safety up to `stop`, as `Arm64.safe_until`. -/
def safe_until (E : Ext) (cpu : Cpu) (prog : Program) (stop : State → Prop) (s0 : State)
    (Q : State → Prop) (oom : State → Prop := fun _ => False) : Prop :=
  prog.CodeLoaded s0.mem →
    ∀ s, StepsUntil E cpu prog stop s0 s →
      (stop s ∧ Q s) ∨ (s.status = .OutOfMemory ∧ oom s) ∨ (¬ stop s ∧ s.status = .Running)

/-- Safety up to the first visit to `target_pc`, as `Arm64.safe_until_pc`. -/
abbrev safe_until_pc (E : Ext) (cpu : Cpu) (prog : Program) (target_pc : BitVec 64) (s0 : State)
    (post : State → Prop) (oom : State → Prop := fun _ => False) : Prop :=
  safe_until E cpu prog (fun s => s.pc = target_pc) s0 (fun sf => sf.status = .Running ∧ post sf) oom

/-- Reach `Q` or run forever without faulting, as `Arm64.safe_reaches`. -/
def safe_reaches (E : Ext) (cpu : Cpu) (prog : Program) (s0 : State) (Q : State → Prop) : Prop :=
  prog.CodeLoaded s0.mem →
    (∃ sf, Steps E cpu prog s0 sf ∧ Q sf) ∨
    (∀ s, Steps E cpu prog s0 s → s.status = .Running ∧ ∃ s', Step E cpu prog s s')

/-- Execution from `s` reaches a terminal subroutine outcome for entry state `s0`, as
`Arm64.reaches_outcome`. -/
def reaches_outcome (E : Ext) (cpu : Cpu) (prog : Program) {α : Type} (spec : Spec α) (x : α)
    (R : SepProp) (s0 s : State) : Prop :=
  prog.CodeLoaded s.mem → ∃ sf, Steps E cpu prog s sf ∧ SubroutineOutcome spec x R s0 sf

/-- Total-correctness framed AAPCS64 subroutine triple on `cpu`, as `Arm64.subroutine_ok`. -/
def subroutine_ok (E : Ext) (cpu : Cpu) {α : Type} (prog : Program) (entry_pc : BitVec 64)
    (spec : Spec α) : Prop :=
  ∀ (x : α) (R : SepProp) (s0 : State),
    s0.pc = entry_pc →
    s0.status = .Running →
    (s0.mem ⊨ spec.pre x s0 ∗ R) →
    s0.spAligned = true →
    reaches_outcome E cpu prog spec x R s0 s0

/-- Function-pointer specification, as `Arm64.FnPtrSpec`. -/
abbrev FnPtrSpec (E : Ext) (cpu : Cpu) {α : Type} (prog : Program) (addr : BitVec 64)
    (spec : Spec α) : Prop :=
  subroutine_ok E cpu prog addr spec

/-- Partial-correctness framed subroutine triple, as `Arm64.safe_subroutine_ok`. -/
def safe_subroutine_ok (E : Ext) (cpu : Cpu) {α : Type} (prog : Program) (entry_pc : BitVec 64)
    (spec : Spec α) : Prop :=
  ∀ (x : α) (R : SepProp) (s0 : State),
    AapcsEntry s0 entry_pc →
    (s0.mem ⊨ spec.pre x s0 ∗ R) →
    safe_reaches E cpu prog s0 (SubroutineOutcome spec x R s0)

/-- Partial-correctness function-pointer specification, as `Arm64.SafeFnPtrSpec`. -/
abbrev SafeFnPtrSpec (E : Ext) (cpu : Cpu) {α : Type} (prog : Program) (addr : BitVec 64)
    (spec : Spec α) : Prop :=
  safe_subroutine_ok E cpu prog addr spec

/-- Termination by `exit`/`exit_group` with status `code`, as `Arm64.exits_with`. -/
def exits_with (E : Ext) (cpu : Cpu) (prog : Program) (code : BitVec 64) (s0 : State)
    (post : State → Prop) (oom : State → Prop := fun _ => False) : Prop :=
  prog.CodeLoaded s0.mem →
    ∃ sf, Steps E cpu prog s0 sf ∧
      ((sf.status = .Exited code ∧ post sf) ∨ (sf.status = .OutOfMemory ∧ oom sf))

/-- Framed contract for code that ends by `exit`, as `Arm64.exit_ok`. -/
def exit_ok (E : Ext) (cpu : Cpu) {α : Type} (prog : Program) (entry_pc : BitVec 64)
    (code : α → BitVec 64) (spec : Spec α) : Prop :=
  ∀ (x : α) (R : SepProp) (s0 : State),
    s0.pc = entry_pc →
    s0.status = .Running →
    (s0.mem ⊨ spec.pre x s0 ∗ R) →
    exits_with E cpu prog (code x) s0
      (fun sf => sf.mem ⊨ spec.post x s0 sf ∗ R)
      (fun sf => sf.mem ⊨ spec.onOom x s0 sf ∗ R)

/-- Subroutine correctness by symbol name, as `Arm64.Program.subroutineOk`. -/
abbrev Program.subroutineOk (E : Ext) (cpu : Cpu) {S α : Type} [ToBaseSpec S α] (prog : Program)
    (fnName : String) (spec : S) : Prop :=
  subroutine_ok E cpu prog (prog.fnAddr fnName) (ToBaseSpec.toSpec spec prog.base)

/-- Partial-correctness subroutine contract by symbol name, as `Arm64.Program.safeSubroutineOk`. -/
abbrev Program.safeSubroutineOk (E : Ext) (cpu : Cpu) {S α : Type} [ToBaseSpec S α]
    (prog : Program) (fnName : String) (spec : S) : Prop :=
  safe_subroutine_ok E cpu prog (prog.fnAddr fnName) (ToBaseSpec.toSpec spec prog.base)

/-- Layout-generic correctness of an exported function, as `Arm64.Obj.PlacedLib.subroutineOk`. -/
abbrev PlacedLib.subroutineOk (E : Ext) (cpu : Cpu) {S α : Type} [ToBaseSpec S α]
    (lib : Obj.PlacedLib) (fnName : String) (spec : Obj.Placement → S)
    (externs : String → Option (State → State) := fun _ => none)
    (overrides : String → Option (State → State) := fun _ => none) : Prop :=
  fnName ∈ lib.exports ∧ ∀ pl : Obj.Placement, lib.Placeable pl →
    subroutine_ok E cpu (lib.program pl externs overrides) (lib.fnAddr pl fnName)
      (ToBaseSpec.toSpec (spec pl) pl.base)

/-- Layout-generic correctness for a multi-block library, as
`Arm64.Obj.MultiPlacedLib.subroutineOk`. -/
abbrev MultiPlacedLib.subroutineOk (E : Ext) (cpu : Cpu) {S α : Type} [ToBaseSpec S α]
    (lib : Obj.MultiPlacedLib) (fnName : String) (spec : Obj.MultiPlacement → S)
    (externs : String → Option (State → State) := fun _ => none)
    (overrides : String → Option (State → State) := fun _ => none) : Prop :=
  fnName ∈ lib.exports ∧ ∃ i off, Obj.lookupBlockSym fnName lib.blocks = some (i, off) ∧
    ∀ mpl : Obj.MultiPlacement, lib.Placeable mpl →
      subroutine_ok E cpu (lib.blockProgram mpl i externs overrides) (lib.fnAddr mpl fnName)
        (lib.withCodeLoaded mpl (ToBaseSpec.toSpec (spec mpl) (mpl.base i)))

end Arm64.V2
