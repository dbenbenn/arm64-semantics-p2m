/-
New for prove2.me (semantics v2). Licensed under the Apache License, Version 2.0.

Transfer theorems: v2 is a conservative extension of v1, and v2's judgments are monotone in the
extension and in the CPU. Not trusted: these are proofs.
-/

import Definitions.Def_Arm64V2_Hoare

namespace Arm64.V2

/-- A state no judgment rejects outright: not halted, not faulted. Every terminal outcome a
judgment accepts (normal return, panic, exit, out of memory) is `Good`. -/
def Good (s : State) : Prop :=
  s.status ≠ .Halted ∧ ∀ m, s.status ≠ .Exception m

theorem good_of_running {s : State} (h : s.status = .Running) : Good s := by
  refine ⟨?_, ?_⟩ <;> intros <;> simp_all

theorem good_of_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 sf : State}
    (h : SubroutineOutcome spec x R s0 sf) : Good sf := by
  rcases h with ⟨⟨_, _, hst⟩, _⟩ | ⟨hst, _⟩ | ⟨c, hst, _⟩ | ⟨hst, _⟩ <;>
    exact ⟨by simp [hst], by intro m; simp [hst]⟩

theorem v1_step_running {prog : Program} {s t : State} (h : Arm64.Step prog s t) :
    s.status = .Running := by
  cases h <;> assumption

theorem step_running {E : Ext} {cpu : Cpu} {prog : Program} {s t : State}
    (h : Step E cpu prog s t) : s.status = .Running := by
  cases h <;> assumption

/-- v1 leaves an EL0 `MIDR_EL1` read unmodeled: the run faults. -/
theorem v1_midr_faults (prog : Program) (rt : Reg) (s : State) :
    (prog.evalInst (.sysReg true midrSysReg rt) s).status =
      .Exception "unmodeled system register" := by
  rfl

theorem fetchMem_of_v1 {E : Ext} {prog : Program} {m : Memory} {pc : BitVec 64} {i : Arm64.Instr}
    (h : prog.fetchMem m pc = some i) : fetchMem E prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold fetchMem decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

/-! ## v1 → v2 -/

/-- On a CPU reporting every capability bit, a v1 step that does not halt or fault is a v2 step,
for every extension. -/
theorem step_of_v1 {E : Ext} {cpu : Cpu} (hcpu : ∀ b, cpu.has b = true) {prog : Program}
    {s t : State} (h : Arm64.Step prog s t) (hg : Good t) : Step E cpu prog s t := by
  cases h with
  | exec h_run h_fetch =>
    rename_i inst
    have hf := fetchMem_of_v1 (E := E) h_fetch
    have hx : execDecoded cpu prog (Decoded.base (E := E) inst) s = prog.evalInst inst s := by
      have hall : cpu.hasAll (Decoded.base (E := E) inst).reqs = true := by
        simp [Cpu.hasAll, hcpu]
      simp only [execDecoded, hall, if_true, execBase]
      split
      · rename_i sysreg rt
        split
        · rename_i hm
          subst hm
          exact absurd (v1_midr_faults prog rt s) (hg.2 _)
        · rfl
      · rfl
    rw [← hx]
    exact Step.exec h_run hf
  | halt_unmapped => exact absurd rfl hg.1
  | externHook h_run h_ext h_keep h_symtab => exact Step.externHook h_run h_ext h_keep h_symtab
  | extern_fault => exact absurd rfl (hg.2 _)

theorem steps_of_v1 {E : Ext} {cpu : Cpu} (hcpu : ∀ b, cpu.has b = true) {prog : Program}
    {s t : State} (h : Arm64.Steps prog s t) (hg : Good t) : Steps E cpu prog s t := by
  induction h with
  | refl => exact Steps.refl _
  | step h1 h2 ih =>
    rename_i s1 s2 s3
    have hg2 : Good s2 := by
      cases h2 with
      | refl => exact hg
      | step h3 _ => exact good_of_running (v1_step_running h3)
    exact Steps.step (step_of_v1 hcpu h1 hg2) (ih hg)

/-- **v1 proofs carry over.** A v1 `subroutine_ok` holds in v2, for every extension and every
CPU reporting every capability bit. -/
theorem subroutine_ok_of_v1 {E : Ext} {cpu : Cpu} (hcpu : ∀ b, cpu.has b = true) {α : Type}
    {prog : Program} {entry : BitVec 64} {spec : Spec α}
    (h : Arm64.subroutine_ok prog entry spec) : subroutine_ok E cpu prog entry spec := by
  intro x R s0 hpc hrun hpre hsp hcode
  obtain ⟨sf, hsteps, hout⟩ := h x R s0 hpc hrun hpre hsp hcode
  exact ⟨sf, steps_of_v1 hcpu hsteps (good_of_outcome hout), hout⟩

/-! ## Larger extension, more capable CPU -/

/-- `cpu'` reports every bit `cpu` reports, and the same `MIDR_EL1`. -/
def Cpu.Le (cpu cpu' : Cpu) : Prop :=
  (∀ b, cpu.has b = true → cpu'.has b = true) ∧ cpu'.midr = cpu.midr

theorem hasAll_mono {cpu cpu' : Cpu} (hle : Cpu.Le cpu cpu') {bs : List HwcapBit}
    (h : cpu.hasAll bs = true) : cpu'.hasAll bs = true := by
  simp only [Cpu.hasAll, List.all_eq_true] at h ⊢
  exact fun b hb => hle.1 b (h b hb)

theorem step_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu} (hle : Cpu.Le cpu cpu')
    {prog : Program} {s t : State} (h : Step E cpu prog s t) (hg : Good t) :
    Step E' cpu' prog s t := by
  cases h with
  | exec h_run h_fetch =>
    rename_i d
    -- A step that raised `SIGILL` is not `Good`.
    have hall : cpu.hasAll d.reqs = true := by
      cases hn : cpu.hasAll d.reqs
      · simp only [execDecoded, hn] at hg
        exact absurd rfl (hg.2 _)
      · rfl
    unfold fetchMem at h_fetch
    split at h_fetch
    · simp at h_fetch
    · split at h_fetch
      · simp at h_fetch
      · split at h_fetch
        · simp at h_fetch
        · rename_i h1 h2 h3
          unfold decode at h_fetch
          split at h_fetch
          · -- a v1 instruction
            rename_i i hdec
            simp only [Option.some.injEq] at h_fetch
            subst h_fetch
            have hf : fetchMem E' prog s.mem s.pc = some (.base i) := by
              unfold fetchMem decode; simp [h1, h2, h3, hdec]
            have hall' : cpu'.hasAll (Decoded.base (E := E') i).reqs = true :=
              hasAll_mono hle hall
            have hge : execDecoded cpu prog (Decoded.base (E := E) i) s = execBase cpu prog i s := by
              unfold execDecoded; rw [if_pos hall]
            have hge' : execDecoded cpu' prog (Decoded.base (E := E') i) s =
                execBase cpu' prog i s := by
              unfold execDecoded; rw [if_pos hall']
            rw [hge] at hg
            have hb : execBase cpu' prog i s = execBase cpu prog i s := by
              unfold execBase
              split
              · rename_i sysreg rt
                by_cases hm : sysreg = midrSysReg
                · by_cases hcp : cpu.has Hwcap.CPUID = true
                  · simp [hm, hcp, hle.1 _ hcp, hle.2]
                  · -- `cpu` raised SIGILL: not `Good`.
                    exfalso
                    simp only [execBase, hm, if_true, hcp] at hg
                    exact hg.2 _ rfl
                · simp [hm]
              · rfl
            rw [hge, ← hb, ← hge']
            exact Step.exec h_run hf
          · -- an extension instruction
            rename_i hdec
            obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h_fetch
            obtain ⟨i', hi', hreq, hexec⟩ := hE _ _ hi
            have hf : fetchMem E' prog s.mem s.pc = some (.ext i') := by
              unfold fetchMem decode; simp [h1, h2, h3, hdec, hi']
            have hall' : cpu'.hasAll (Decoded.ext (E := E') i').reqs = true := by
              simp only [Decoded.reqs, hreq]; exact hasAll_mono hle hall
            have hx : execDecoded cpu' prog (Decoded.ext (E := E') i') s =
                execDecoded cpu prog (Decoded.ext (E := E) i) s := by
              simp only [Decoded.reqs] at hall hall'
              simp only [execDecoded, Decoded.reqs, hall', hall, if_true, hexec]
            rw [← hx]
            exact Step.exec h_run hf
  | halt_unmapped => exact absurd rfl hg.1
  | externHook h_run h_ext h_keep h_symtab => exact Step.externHook h_run h_ext h_keep h_symtab
  | extern_fault => exact absurd rfl (hg.2 _)

theorem steps_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu} (hle : Cpu.Le cpu cpu')
    {prog : Program} {s t : State} (h : Steps E cpu prog s t) (hg : Good t) :
    Steps E' cpu' prog s t := by
  induction h with
  | refl => exact Steps.refl _
  | step h1 h2 ih =>
    rename_i s1 s2 s3
    have hg2 : Good s2 := by
      cases h2 with
      | refl => exact hg
      | step h3 _ => exact good_of_running (step_running h3)
    exact Steps.step (step_mono hE hle h1 hg2) (ih hg)

/-- **Monotonicity.** A v2 `subroutine_ok` stays true for a larger extension and for a CPU that
reports more capability bits (with the same `MIDR_EL1`). -/
theorem subroutine_ok_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu}
    (hle : Cpu.Le cpu cpu') {α : Type} {prog : Program} {entry : BitVec 64} {spec : Spec α}
    (h : subroutine_ok E cpu prog entry spec) : subroutine_ok E' cpu' prog entry spec := by
  intro x R s0 hpc hrun hpre hsp hcode
  obtain ⟨sf, hsteps, hout⟩ := h x R s0 hpc hrun hpre hsp hcode
  exact ⟨sf, steps_mono hE hle hsteps (good_of_outcome hout), hout⟩

theorem Ext.extends_refl (E : Ext) : E.Extends E :=
  fun _ i h => ⟨i, h, rfl, rfl⟩

theorem Ext.empty_extends (E : Ext) : Ext.empty.Extends E :=
  fun _ i _ => nomatch i

theorem Ext.extends_append_left (E₁ E₂ : Ext) : E₁.Extends (E₁.append E₂) := by
  intro w i h
  exact ⟨.inl i, by simp [Ext.append, h], rfl, rfl⟩

theorem Cpu.le_refl (cpu : Cpu) : Cpu.Le cpu cpu := ⟨fun _ h => h, rfl⟩

theorem Cpu.full_has (m : BitVec 64) (b : HwcapBit) : (Cpu.full m).has b = true := by
  cases b with
  | mk w n =>
    cases w <;> simp only [Cpu.has, Cpu.full] <;> rw [BitVec.getLsbD_allOnes] <;> simp [n.isLt]

theorem Cpu.le_full (cpu : Cpu) : Cpu.Le cpu (Cpu.full cpu.midr) :=
  ⟨fun b _ => Cpu.full_has _ b, rfl⟩

/-- **v1 proofs carry over**, stated for `Cpu.full`. -/
theorem subroutine_ok_of_v1_full {E : Ext} (m : BitVec 64) {α : Type} {prog : Program}
    {entry : BitVec 64} {spec : Spec α} (h : Arm64.subroutine_ok prog entry spec) :
    subroutine_ok E (Cpu.full m) prog entry spec :=
  subroutine_ok_of_v1 (Cpu.full_has m) h

end Arm64.V2
