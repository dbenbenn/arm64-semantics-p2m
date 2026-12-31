import Definitions.Def_Libc_Strings
import Mathlib.Data.Nat.Find
import Std.Tactic.BVDecide
open Arm64 VerifiedLibraries.Musl Libc

/- Non-vacuity and joint consistency: one hook per function meets each contract for every ghost, frame and state. -/

def retx (s : State) (r : BitVec 64) (m : Memory) : State :=
  { (s.writeReg64 .x0 r) with pc := s.readReg64 Reg.lr, mem := m }

theorem x0_retx (s r m) : (retx s r m).readReg64 .x0 = r := by
  simp [retx, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem out {α} (spec : Spec α) (x R) (s0 : State) (r m) (hr : s0.status = .Running)
    (hp : (retx s0 r m).mem ⊨ spec.post x s0 (retx s0 r m) ∗ R) :
    SubroutineOutcome spec x R s0 (retx s0 r m) := by
  refine Or.inl ⟨⟨rfl, ?_, hr⟩, ⟨?_, ?_⟩, hp⟩
  · simp [retx, State.writeReg64]
  · simp [retx, State.writeReg64]
  · simp [CalleeSavedPreserved, calleeSavedVRegs, retx, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.fp]

theorem disj_empty_left (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
  intro γ k oa v H; rcases H with ⟨h1, _⟩ | ⟨_, h1⟩ <;> cases h1
theorem empty_union (h : Heap) : Heap.empty.union h = h := by
  cases h; simp [Heap.union, Heap.empty]

theorem union_assoc (a b c : Heap) : (a.union b).union c = a.union (b.union c) := by
  ext1
  · funext x; simp only [Heap.union]; cases a.phys x <;> rfl
  · funext g k; simp only [Heap.union]; cases a.auth g k <;> rfl
  · funext g k; simp only [Heap.union]; cases a.frag g k <;> rfl
  · funext x; simp only [Heap.union, Bool.or_assoc]

theorem reassoc {a b c : Heap} (dab : a.Disjoint b) (d : (a.union b).Disjoint c) :
    b.Disjoint c ∧ a.Disjoint (b.union c) := by
  obtain ⟨p1, q1, r1, s1, t1⟩ := dab
  obtain ⟨p, q, r, s, t⟩ := d
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have H := p x; have H1 := p1 x; simp only [Heap.union] at H
    cases ha : a.phys x <;> cases hb : b.phys x <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro g k
    have H := q g k; have H1 := q1 g k; simp only [Heap.union] at H
    cases ha : a.auth g k <;> cases hb : b.auth g k <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro g k
    have H := r g k; have H1 := r1 g k; simp only [Heap.union] at H
    cases ha : a.frag g k <;> cases hb : b.frag g k <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro g k oa v H
    refine s g k oa v ?_
    have A := q g k; have A1 := q1 g k; have B := r g k; have B1 := r1 g k
    simp only [Heap.union] at A B ⊢
    rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, h2⟩; cases ha : a.auth g k <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
    · right; refine ⟨h1, ?_⟩; cases ha : a.frag g k <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro x
    have H := t x; have H1 := t1 x; simp only [Heap.union] at H
    cases ha : a.mapped x <;> cases hb : b.mapped x <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro x
    have H := p x; have H1 := p1 x; simp only [Heap.union] at H ⊢
    cases ha : a.phys x <;> cases hb : b.phys x <;> cases hc : c.phys x <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro g k
    have H := q g k; have H1 := q1 g k; simp only [Heap.union] at H ⊢
    cases ha : a.auth g k <;> cases hb : b.auth g k <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro g k
    have H := r g k; have H1 := r1 g k; simp only [Heap.union] at H ⊢
    cases ha : a.frag g k <;> cases hb : b.frag g k <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)
  · intro g k oa v H
    simp only [Heap.union] at H
    rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases hb : b.frag g k
      · simp [hb] at h2
        refine s g k oa v (Or.inl ⟨?_, h2⟩); simp [Heap.union, h1]
      · simp [hb] at h2; subst h2; exact s1 g k oa _ (Or.inl ⟨h1, hb⟩)
    · cases hb : b.auth g k
      · simp [hb] at h1
        refine s g k oa v (Or.inr ⟨h1, ?_⟩); simp [Heap.union, h2]
      · simp [hb] at h1; subst h1; exact s1 g k _ v (Or.inr ⟨hb, h2⟩)
  · intro x
    have H := t x; have H1 := t1 x; simp only [Heap.union] at H ⊢
    cases ha : a.mapped x <;> cases hb : b.mapped x <;> (clear s s1; simp_all) <;> first | done | (obtain ⟨_, rfl, rfl⟩ := H1; exact H)

/- peel `(⌜a⌝ ∗ P ∗ S) ∗ R` and rebuild `(⌜b⌝ ∗ P) ∗ S ∗ R` on the same heap -/
theorem sat_ro {a b : Prop} {P S R : SepProp} {m : Memory}
    (h : m ⊨ (⌜a⌝ ∗ P ∗ S) ∗ R) :
    a ∧ (∃ hp, P.holds hp ∧ ∀ i c, hp.phys i = some c → ∃ h0 : Heap, h0.Matches m ∧ h0.phys i = some c) ∧
      (b → m ⊨ ((⌜b⌝ ∗ P) ∗ S) ∗ R) := by
  obtain ⟨h, ⟨h1, hR, d1, e1, ⟨e, h2, d2, e2, ⟨he, ha⟩, ⟨hP, hS, d3, e3, pP, pS⟩⟩, pR⟩, hm⟩ := h
  subst he; rw [empty_union] at e2; subst e2 e3 e1
  refine ⟨ha, ⟨hP, pP, fun i c hc => ⟨_, hm, by simp [Heap.union, hc]⟩⟩, fun hb => ?_⟩
  refine ⟨_, ?_, hm⟩
  exact ⟨hP.union hS, hR, d1, rfl, ⟨hP, hS, d3, rfl, ⟨Heap.empty, hP, disj_empty_left _, (empty_union _).symm, ⟨rfl, hb⟩, pP⟩, pS⟩, pR⟩

/- what `Shows` says about memory -/
theorem mem_of_shows {P : SepProp} {p bs} (hs : Shows P p bs) (m : Memory) (hp : Heap) (pP : P.holds hp)
    (sub : ∀ i c, hp.phys i = some c → ∃ h0 : Heap, h0.Matches m ∧ h0.phys i = some c) :
    ∀ i b, bs[i]? = some b → m.read8 (p + BitVec.ofNat 64 i) = b := by
  intro i b hi
  obtain ⟨f, x, y, _, e, px, _⟩ := hs hp pP i b hi
  have hx : ∃ c, hp.phys (p + BitVec.ofNat 64 i) = some c ∧ (c = .rw b ∨ c = .ro b) := by
    rw [e]; cases f
    · obtain ⟨u, v, _, e2, pu, pv⟩ := (px : (pointsTo8 _ b ∗ emp).holds x)
      subst e2 pu pv; exact ⟨.rw b, by simp [Heap.union, Heap.singleton], Or.inl rfl⟩
    · obtain ⟨u, v, _, e2, pu, pv⟩ := (px : (pointsTo8RO _ b ∗ emp).holds x)
      subst e2 pu pv; exact ⟨.ro b, by simp [Heap.union, Heap.singletonRO], Or.inr rfl⟩
  obtain ⟨c, hc, hcb⟩ := hx
  obtain ⟨h0, hm, h0c⟩ := sub _ _ hc
  have := hm.1 _ _ h0c
  rcases hcb with rfl | rfl <;> exact this.1

set_option maxRecDepth 4000 in
theorem addr_wrap (p : BitVec 64) (j : Nat) : p + BitVec.ofNat 64 (j + 2^64) = p + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 (2^64) = 0#64 from BitVec.eq_of_toNat_eq (by simp), BitVec.add_zero]

/- a string shown by memory is shorter than 2^64, and its NUL is the first zero byte -/
open Classical in
theorem str_facts {p t} {m : Memory} (h0 : 0#8 ∉ t)
    (hm : ∀ i b, (t ++ [0#8])[i]? = some b → m.read8 (p + BitVec.ofNat 64 i) = b) :
    t.length < 2^64 ∧ (∀ h : ∃ n : Nat, m.read8 (p + BitVec.ofNat 64 n) = 0#8, Nat.find h = t.length) ∧
    (∃ n : Nat, m.read8 (p + BitVec.ofNat 64 n) = 0#8) := by
  have nz : ∀ j, j < t.length → m.read8 (p + BitVec.ofNat 64 j) ≠ 0#8 := by
    intro j hj
    rw [hm j t[j] (by rw [List.getElem?_append_left hj]; simp [hj])]
    intro e; exact h0 (e ▸ List.getElem_mem hj)
  have z : m.read8 (p + BitVec.ofNat 64 t.length) = 0#8 := hm _ _ (by simp)
  refine ⟨?_, fun h => ?_, ⟨_, z⟩⟩
  · apply Nat.lt_of_not_le; intro hle
    have e : t.length = (t.length - 2^64) + 2^64 := by omega
    rw [e, addr_wrap] at z
    exact nz _ (by omega) z
  · exact (Nat.find_eq_iff h).2 ⟨z, fun j hj => nz j hj⟩

open Classical in
noncomputable def len (m : Memory) (p : BitVec 64) : Nat :=
  if h : ∃ n : Nat, m.read8 (p + BitVec.ofNat 64 n) = 0#8 then Nat.find h else 0

theorem len_eq {p t} {m : Memory} (h0 : 0#8 ∉ t)
    (hm : ∀ i b, (t ++ [0#8])[i]? = some b → m.read8 (p + BitVec.ofNat 64 i) = b) : len m p = t.length := by
  obtain ⟨_, f, e⟩ := str_facts h0 hm
  unfold len; rw [dif_pos e]; exact f e

/- generic read-only hook -/
theorem ro_ok {α} (regs : α → State → Prop) (P : α → SepProp) (fact : α → State → Prop) (val : State → BitVec 64)
    (H : ∀ x (s0 : State), regs x s0 → ∀ hp, (P x).holds hp →
        (∀ i c, hp.phys i = some c → ∃ h0 : Heap, h0.Matches s0.mem ∧ h0.phys i = some c) →
        fact x (retx s0 (val s0) s0.mem)) :
    HookOk (fun s0 => retx s0 (val s0) s0.mem) (cExtern regs P (fun x sf => ⌜fact x sf⌝ ∗ P x)) := by
  intro x R s0 hr hp _
  refine ⟨fun a _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, out _ _ _ _ _ _ hr ?_⟩
  have := sat_ro (b := fact x (retx s0 (val s0) s0.mem)) hp
  obtain ⟨ha, ⟨h1, p1, sub⟩, k⟩ := this
  exact k (H x s0 ha h1 p1 sub)

theorem strlen_sat : ∃ f, HookOk f Libc.strlenSpec := by
  refine ⟨_, ro_ok _ _ _ (fun s0 => BitVec.ofNat 64 (len s0.mem (s0.readReg64 .x0))) ?_⟩
  rintro ⟨P, p, t⟩ s0 ⟨h0, h0n, hs⟩ hp pP sub
  have hm := mem_of_shows hs _ hp pP sub
  show ((retx _ _ _).readReg64 .x0).toNat = t.length
  rw [x0_retx, h0, len_eq h0n hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (str_facts h0n hm).1]

def intRet (d : Int) : BitVec 64 := (BitVec.ofInt 32 d.sign).setWidth 64
theorem intRet_ok (s r m) (d : Int) (e : r = intRet d) : ((retx s r m).readReg32 .x0).toInt.sign = d.sign := by
  unfold State.readReg32; rw [x0_retx, e, intRet]
  have : ((BitVec.ofInt 32 d.sign).setWidth 64).truncate 32 = BitVec.ofInt 32 d.sign := by
    ext i hi; simp [hi]
  rw [this]
  rcases Int.lt_trichotomy d 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; decide
  · subst h; decide
  · rw [Int.sign_eq_one_of_pos h]; decide

def bytes (m : Memory) (p : BitVec 64) (n : Nat) : List (BitVec 8) := (List.range n).map fun i => m.read8 (p + BitVec.ofNat 64 i)
theorem bytes_eq {m p bs} (hm : ∀ i b, bs[i]? = some b → m.read8 (p + BitVec.ofNat 64 i) = b) : bytes m p bs.length = bs := by
  apply List.ext_getElem (by simp [bytes])
  intro i h1 h2; simp [bytes]; exact hm i _ (by simp [h2])

theorem memcmp_sat : ∃ f, HookOk f Libc.memcmpSpec := by
  refine ⟨_, ro_ok _ _ _ (fun s0 => intRet (firstDiff (bytes s0.mem (s0.readReg64 .x0) (s0.readReg64 .x2).toNat)
    (bytes s0.mem (s0.readReg64 .x1) (s0.readReg64 .x2).toNat))) ?_⟩
  rintro ⟨P, p, q, bs, cs⟩ s0 ⟨h0, h1, h2, h3, s1, s2⟩ hp pP sub
  apply intRet_ok
  rw [h0, h1, h2]
  conv_lhs => arg 1; arg 2; arg 3; rw [← h3]
  rw [bytes_eq (mem_of_shows s1 _ hp pP sub), bytes_eq (mem_of_shows s2 _ hp pP sub)]

theorem strcmp_sat : ∃ f, HookOk f Libc.strcmpSpec := by
  refine ⟨_, ro_ok _ _ _ (fun s0 => intRet (firstDiff (bytes s0.mem (s0.readReg64 .x0) (len s0.mem (s0.readReg64 .x0) + 1))
    (bytes s0.mem (s0.readReg64 .x1) (len s0.mem (s0.readReg64 .x1) + 1)))) ?_⟩
  rintro ⟨P, p, q, t, u⟩ s0 ⟨h0, h1, ⟨n1, s1⟩, ⟨n2, s2⟩⟩ hp pP sub
  have m1 := mem_of_shows s1 _ hp pP sub
  have m2 := mem_of_shows s2 _ hp pP sub
  apply intRet_ok
  rw [h0, h1, len_eq n1 m1, len_eq n2 m2]
  have a := bytes_eq m1; have b := bytes_eq m2
  simp only [List.length_append, List.length_singleton] at a b
  rw [a, b]

open Classical in
noncomputable def chr (m : Memory) (p : BitVec 64) (c : BitVec 8) (n : Nat) : BitVec 64 :=
  if h : ∃ i : Nat, i < n ∧ m.read8 (p + BitVec.ofNat 64 i) = c then p + BitVec.ofNat 64 (Nat.find h) else 0#64

theorem memchr_sat : ∃ f, HookOk f Libc.memchrSpec := by
  refine ⟨_, ro_ok _ _ _ (fun s0 => chr s0.mem (s0.readReg64 .x0) ((s0.readReg32 .x1).setWidth 8) (s0.readReg64 .x2).toNat) ?_⟩
  rintro ⟨P, p, bs, c⟩ s0 ⟨h0, h1, hs, hn⟩ hp pP sub
  have hm := mem_of_shows hs _ hp pP sub
  show (retx _ _ _).readReg64 .x0 = _
  rw [x0_retx, h0, h1]
  have hle : bs.length ≤ (s0.readReg64 .x2).toNat := by omega
  unfold chr
  cases e : bs.idxOf? (c.setWidth 8) with
  | none =>
    have hni : c.setWidth 8 ∉ bs := List.idxOf?_eq_none_iff.1 e
    have hl : bs.length = (s0.readReg64 .x2).toNat := by
      rcases hn with h | ⟨_, h⟩
      · exact h
      · exact absurd h hni
    rw [dif_neg]
    rintro ⟨i, hi, he⟩
    have hi' : i < bs.length := by omega
    rw [hm i bs[i] (by simp [hi'])] at he
    exact hni (he ▸ List.getElem_mem hi')
  | some i =>
    obtain ⟨hi, hc, hmin⟩ := List.idxOf?_eq_some_iff.1 e
    have at_i : i < (s0.readReg64 .x2).toNat ∧ s0.mem.read8 (p + BitVec.ofNat 64 i) = c.setWidth 8 :=
      ⟨by omega, hm i _ (by rw [List.getElem?_eq_getElem hi]; simpa using hc)⟩
    have ex : ∃ i : Nat, i < (s0.readReg64 .x2).toNat ∧ s0.mem.read8 (p + BitVec.ofNat 64 i) = c.setWidth 8 := ⟨i, at_i⟩
    rw [dif_pos ex]
    simp only
    congr 2
    rw [Nat.find_eq_iff]
    refine ⟨at_i, fun j hj => ?_⟩
    rintro ⟨_, he⟩
    have hj' : j < bs.length := by omega
    rw [hm j bs[j] (by simp [hj'])] at he
    exact hmin j hj (by simpa using he)

theorem wide_get (ws : List (BitVec 32)) (k j : Nat) (hk : k < ws.length) (hj : j < 4) :
    (wideBytes ws)[4*k+j]? = some (ws[k].extractLsb' (8*j) 8) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => rcases j with _|_|_|_|j <;> first | rfl | omega
    | succ k =>
      have : 4*(k+1)+j = (4*k+j)+1+1+1+1 := by omega
      rw [this]; simpa [wideBytes] using ih k (by simpa using hk)

def zw (m : Memory) (p : BitVec 64) (k : Nat) : Prop := ∀ j, j < 4 → m.read8 (p + BitVec.ofNat 64 (4*k+j)) = 0#8
open Classical in
noncomputable def wlen (m : Memory) (p : BitVec 64) : Nat := if h : ∃ k, zw m p k then Nat.find h else 0

theorem wcslen_sat : ∃ f, HookOk f Libc.wcslenSpec := by
  refine ⟨_, ro_ok _ _ _ (fun s0 => BitVec.ofNat 64 (wlen s0.mem (s0.readReg64 .x0))) ?_⟩
  rintro ⟨P, p, ws⟩ s0 ⟨h0, al, h0n, hs⟩ hp pP sub
  have hm := mem_of_shows hs _ hp pP sub
  show ((retx _ _ _).readReg64 .x0).toNat = ws.length
  have val : ∀ k j, (hk : k < (ws ++ [0#32]).length) → j < 4 →
      s0.mem.read8 (p + BitVec.ofNat 64 (4*k+j)) = (ws ++ [0#32])[k].extractLsb' (8*j) 8 :=
    fun k j hk hj => hm _ _ (wide_get _ k j hk hj)
  have z : zw s0.mem p ws.length := by
    intro j hj; rw [val ws.length j (by simp) hj]; simp
  have nz : ∀ k, k < ws.length → ¬ zw s0.mem p k := by
    intro k hk hz
    have : ws[k] = 0#32 := by
      have h0' := hz 0 (by omega); have h1' := hz 1 (by omega); have h2' := hz 2 (by omega); have h3' := hz 3 (by omega)
      rw [val k _ (by simp; omega) (by omega)] at h0' h1' h2' h3'
      rw [List.getElem_append_left hk] at h0' h1' h2' h3'
      generalize ws[k] = w at *
      simp at h0' h1' h2' h3'; bv_decide
    exact h0n (this ▸ List.getElem_mem hk)
  have small : 4 * ws.length < 2^64 := by
    apply Nat.lt_of_not_le; intro hle
    refine nz (ws.length - 2^62) (by omega) (fun j hj => ?_)
    have := z j hj
    have e : 4*ws.length+j = (4*(ws.length - 2^62)+j) + 2^64 := by omega
    rwa [e, addr_wrap] at this
  have ex : ∃ k, zw s0.mem p k := ⟨_, z⟩
  have : wlen s0.mem p = ws.length := by
    unfold wlen; rw [dif_pos ex]; classical exact (Nat.find_eq_iff ex).2 ⟨z, nz⟩
  rw [x0_retx, h0, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

#print axioms strlen_sat
#print axioms memcmp_sat
#print axioms strcmp_sat
#print axioms memchr_sat
#print axioms wcslen_sat

def off (a d : BitVec 64) : Nat := (a - d).toNat

/- `d ↦ₛ bs` as one heap -/
def bheap (d : BitVec 64) (bs : List (BitVec 8)) : Heap :=
  { phys := fun a => (bs[off a d]?).map HeapCell.rw }

theorem pts_bheap (bs) : ∀ d : BitVec 64, bs.length ≤ 2^64 → (d ↦ₛ bs).holds (bheap d bs) := by
  induction bs with
  | nil => intro d _; show bheap d [] = Heap.empty; simp [bheap, Heap.empty]
  | cons b bs ih =>
    intro d hl
    simp only [List.length_cons] at hl
    have key : ∀ a : BitVec 64, a ≠ d → off a d = (a - (d + 1#64)).toNat + 1 := by
      intro a ha
      show (a - d).toNat = (a - (d + 1#64)).toNat + 1
      have h1 : (a - d) ≠ 0#64 := fun h => ha (by bv_decide)
      have h2 : (a - d).toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have e : a - (d + 1#64) = (a - d) - 1#64 := by bv_decide
      rw [e]; bv_omega
    have top : off d (d+1#64) = 2^64 - 1 := by
      unfold off
      have : d - (d+1#64) = BitVec.allOnes 64 := by bv_decide
      rw [this]; simp
    have tl : (bheap (d+1#64) bs).phys d = none := by
      simp only [bheap, top, Option.map_eq_none_iff]; exact List.getElem?_eq_none (by omega)
    refine ⟨Heap.singleton d b, bheap (d+1#64) bs, ?_, ?_, rfl, ih _ (by omega)⟩
    · refine ⟨fun a => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases ha : a = d
        · subst ha; exact Or.inr (Or.inl tl)
        · exact Or.inl (by simp [Heap.singleton, ha])
      · intro g k oa v H; rcases H with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · ext1
      · funext a
        by_cases ha : a = d
        · subst ha; simp [bheap, Heap.union, Heap.singleton, show off a a = 0 by simp [off]]
        · simp only [bheap, Heap.union, Heap.singleton, ha, if_false, key a ha, List.getElem?_cons_succ]; rfl
      all_goals rfl

/- replace the exclusively owned bytes of `a` by those of `a'` -/
structure Swap (a a' : Heap) : Prop where
  dom : ∀ z, a'.phys z = none ↔ a.phys z = none
  isrw : ∀ z c, a.phys z = some c → ∃ b, c = HeapCell.rw b
  auth : a'.auth = a.auth
  frag : a'.frag = a.frag
  mapped : a'.mapped = a.mapped

theorem Swap.disj {a a' y : Heap} (s : Swap a a') (d : a.Disjoint y) : a'.Disjoint y := by
  obtain ⟨p, q, r, t, u⟩ := d
  refine ⟨fun z => ?_, by rw [s.auth]; exact q, by rw [s.frag]; exact r, by rw [s.auth, s.frag]; exact t, by rw [s.mapped]; exact u⟩
  rcases p z with h | h | ⟨b, h, _⟩
  · exact Or.inl ((s.dom z).2 h)
  · exact Or.inr (Or.inl h)
  · obtain ⟨_, e⟩ := s.isrw z _ h; cases e

theorem Swap.union {a a' : Heap} (s : Swap a a') (x : Heap) {y} (d : (a.union x).Disjoint y) : (a'.union x).Disjoint y := by
  obtain ⟨p, q, r, t, u⟩ := d
  have ea : (a'.union x).auth = (a.union x).auth := by simp [Heap.union, s.auth]
  have ef : (a'.union x).frag = (a.union x).frag := by simp [Heap.union, s.frag]
  have em : (a'.union x).mapped = (a.union x).mapped := by simp [Heap.union, s.mapped]
  refine ⟨fun z => ?_, by rw [ea]; exact q, by rw [ef]; exact r, by rw [ea, ef]; exact t, by rw [em]; exact u⟩
  have H := p z
  cases ha : a.phys z with
  | none =>
    have ha' := (s.dom z).2 ha
    simp only [Heap.union, ha] at H; simp only [Heap.union, ha']; exact H
  | some c =>
    obtain ⟨b, rfl⟩ := s.isrw z c ha
    simp [Heap.union, ha] at H
    exact Or.inr (Or.inl H)

def cpy (m : Memory) (d p : BitVec 64) (n : Nat) : Memory :=
  ⟨fun a => if off a d < n then (m.cells a).map (fun c => (c.1, m.read8 (p + BitVec.ofNat 64 (off a d))))
    else m.cells a⟩

theorem stpcpy_sat : ∃ f, HookOk f Libc.stpcpySpec := by
  refine ⟨fun s0 => retx s0 (s0.readReg64 .x0 + BitVec.ofNat 64 (len s0.mem (s0.readReg64 .x1)))
    (cpy s0.mem (s0.readReg64 .x0) (s0.readReg64 .x1) (len s0.mem (s0.readReg64 .x1) + 1)), ?_⟩
  rintro ⟨P, d, p, t⟩ R s0 hr hp _
  obtain ⟨h, ⟨h1, hR, d1, e1, ⟨e, h2, d2, e2, ⟨he, ⟨h0, h01, ⟨n1, hs⟩⟩⟩, ⟨h3, hS, d3, e3, ⟨hD, hP, d4, e4, ⟨m0, pD⟩, pP⟩, pS⟩⟩, pR⟩, hm⟩ := hp
  subst he; rw [empty_union] at e2; subst e2 e3 e4 e1
  have hmem := mem_of_shows hs s0.mem hP pP (fun i c hc => ⟨_, hm, by
    have : hD.phys i = none := by
      rcases d4.1 i with h | h | ⟨b, h, _⟩
      · exact h
      · rw [hc] at h; cases h
      · subst pD; simp [regionHeap] at h
    simp [Heap.union, this, hc]⟩)
  have hlen := len_eq n1 hmem
  have small := (str_facts n1 hmem).1
  have hDq : hD = regionHeap d (t.length+1) m0 := pD
  have sw : Swap hD (bheap d (t ++ [0#8])) := by
    subst hDq
    refine ⟨fun z => ?_, fun z c hc => ?_, rfl, rfl, rfl⟩
    · have e : InRegion d (t.length+1) z ↔ off z d < t.length+1 := Iff.rfl
      simp only [bheap, regionHeap, e, Option.map_eq_none_iff, List.getElem?_eq_none_iff, List.length_append, List.length_singleton]
      split <;> simp <;> omega
    · simp only [regionHeap] at hc; split at hc
      · cases hc; exact ⟨_, rfl⟩
      · cases hc
  have hf : (retx s0 (s0.readReg64 .x0 + BitVec.ofNat 64 (len s0.mem (s0.readReg64 .x1)))
      (cpy s0.mem (s0.readReg64 .x0) (s0.readReg64 .x1) (len s0.mem (s0.readReg64 .x1) + 1))).mem = cpy s0.mem d p (t.length+1) := by
    show cpy _ _ _ _ = _
    rw [h0, h01, hlen]
  have inD : ∀ z, off z d < t.length + 1 → hD.phys z = some (.rw (m0.read8 z)) := by
    intro z hz; subst hDq; have e : InRegion d (t.length+1) z := hz
    simp only [regionHeap, if_pos e]
  refine ⟨fun a fz => ?_, rfl, out _ _ _ _ _ _ hr ?_⟩
  · rw [show (retx _ _ _).mem = _ from hf]
    by_cases ha : off a d < t.length + 1
    · have c := inD a ha
      have := hm.1 a (.rw (m0.read8 a)) (by simp [Heap.union, c])
      have fz' : (s0.mem.perm a).frozen = true := fz
      rw [this.2.1] at fz'; exact absurd fz' (by decide)
    · simp [cpy, Memory.read8, Memory.perm, Memory.isLazyFree, Memory.isAnon, ha]
  · rw [hf]
    have pD' : (d ↦ₛ (t ++ [0#8])).holds (bheap d (t ++ [0#8])) := pts_bheap _ _ (by simp; omega)
    have d5 := sw.disj d4
    have d6 := sw.union _ d3
    have d7 := Swap.union sw hP (y := hS) d3
    have d8 : (((bheap d (t ++ [0#8])).union hP).union hS).Disjoint hR := by
      rw [union_assoc]; rw [union_assoc] at d1; exact sw.union _ d1
    refine ⟨(((bheap d (t ++ [0#8])).union hP).union hS).union hR, ?_, ?_⟩
    · refine ⟨_, hR, d8, rfl, ⟨_, hS, d7, rfl, ⟨Heap.empty, _, disj_empty_left _, (empty_union _).symm, ⟨rfl, ?_⟩, ⟨_, hP, d5, rfl, pD', pP⟩⟩, pS⟩, pR⟩
      rw [x0_retx, h0, h01, hlen]
    · simp only [union_assoc] at hm ⊢
      have gh : ∀ g k, ((bheap d (t ++ [0#8])).union (hP.union (hS.union hR))).auth g k = (hD.union (hP.union (hS.union hR))).auth g k ∧
        ((bheap d (t ++ [0#8])).union (hP.union (hS.union hR))).frag g k = (hD.union (hP.union (hS.union hR))).frag g k := by
        intro g k; simp [Heap.union, sw.auth, sw.frag]
      refine ⟨fun a c hc => ?_, ?_, fun a ha => ?_⟩
      · by_cases ha : off a d < t.length + 1
        · have old := hm.1 a (.rw (m0.read8 a)) (by simp [Heap.union, inD a ha])
          have hl : off a d < (t ++ [0#8]).length := by simpa using ha
          have : c = .rw (t ++ [0#8])[off a d] := by
            simp [Heap.union, bheap, List.getElem?_eq_getElem hl] at hc; exact hc.symm
          subst this
          have src := hmem (off a d) _ (List.getElem?_eq_getElem hl)
          obtain ⟨_, op, oz⟩ := old
          cases hcell : s0.mem.cells a with
          | none => simp [Memory.perm, hcell] at op
          | some pc =>
            refine ⟨?_, ?_, ?_⟩
            · simp only [Memory.read8, cpy, if_pos ha, hcell, Option.map_some] at src ⊢; exact src
            · obtain ⟨pp, pb⟩ := pc; cases pp <;> simpa [Memory.perm, cpy, if_pos ha, hcell] using op
            · obtain ⟨pp, pb⟩ := pc; cases pp <;> simpa [Memory.isLazyFree, cpy, if_pos ha, hcell] using oz
        · have dn : hD.phys a = none := by subst hDq; have e : ¬ InRegion d (t.length+1) a := ha; simp only [regionHeap, if_neg e]
          have bn : (bheap d (t ++ [0#8])).phys a = none := (sw.dom a).2 dn
          have := hm.1 a c (by simpa [Heap.union, dn, bn] using hc)
          cases c <;> simpa [cpy, Memory.read8, Memory.perm, Memory.isLazyFree, ha] using this
      · obtain ⟨b, hb⟩ := hm.2.1
        exact ⟨b, fun g hg k => by rw [(gh g k).1, (gh g k).2]; exact hb g hg k⟩
      · have : (hD.union (hP.union (hS.union hR))).mapped a = true := by
          simpa [Heap.union, sw.mapped] using ha
        have := hm.2.2 a this
        by_cases hz : off a d < t.length + 1
        · cases hcell : s0.mem.cells a with
          | none => simp [Memory.perm, hcell] at this
          | some pc => obtain ⟨pp, pb⟩ := pc; cases pp <;> simpa [Memory.perm, Memory.isAnon, cpy, if_pos hz, hcell] using this
        · simpa [Memory.perm, Memory.isAnon, cpy, hz] using this

#print axioms stpcpy_sat


theorem disj_empty_right (h : Heap) : h.Disjoint Heap.empty := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ _ => Or.inr rfl, fun _ _ => Or.inr rfl, ?_, fun _ => Or.inr rfl⟩
  intro γ k oa v H; rcases H with ⟨_, h1⟩ | ⟨h1, _⟩ <;> cases h1
theorem union_empty (h : Heap) : h.union Heap.empty = h := by
  ext1
  · funext x; simp only [Heap.union, Heap.empty]; cases h.phys x <;> rfl
  · funext g k; simp only [Heap.union, Heap.empty]; cases h.auth g k <;> rfl
  · funext g k; simp only [Heap.union, Heap.empty]; cases h.frag g k <;> rfl
  · funext x; simp [Heap.union, Heap.empty]

/- caller-side usability: one buffer lent once serves both arguments, also a suffix of it -/
theorem shows_of_phys (P : SepProp) (p bs)
    (H : ∀ h, P.holds h → ∀ i b, bs[i]? = some b → h.phys (p + BitVec.ofNat 64 i) = some (.rw b)) : Shows P p bs := by
  intro h hh i b hi
  have c := H h hh i b hi
  refine ⟨false, Heap.singleton (p + BitVec.ofNat 64 i) b,
    { h with phys := fun x => if x = p + BitVec.ofNat 64 i then none else h.phys x }, ?_, ?_,
    ⟨_, Heap.empty, ?_, ?_, rfl, rfl⟩, trivial⟩
  · refine ⟨fun a => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
    · by_cases ha : a = p + BitVec.ofNat 64 i
      · exact Or.inr (Or.inl (by simp [ha]))
      · exact Or.inl (by simp [Heap.singleton, ha])
    · intro g k oa v H; rcases H with ⟨h1, _⟩ | ⟨_, h1⟩ <;> cases h1
  · ext1
    · funext x
      by_cases hx : x = p + BitVec.ofNat 64 i
      · subst hx; simpa [Heap.union, Heap.singleton] using c
      · simp [Heap.union, Heap.singleton, hx]
    all_goals (funext; simp [Heap.union, Heap.singleton])
  · exact disj_empty_right _
  · exact (union_empty _).symm

theorem pts_phys (bs) : ∀ (p : BitVec 64) h, (p ↦ₛ bs).holds h → ∀ i b, bs[i]? = some b →
    h.phys (p + BitVec.ofNat 64 i) = some (.rw b) := by
  induction bs with
  | nil => intro p h _ i b hi; simp at hi
  | cons c bs ih =>
    intro p h ⟨s, t, d, e, ps, pt⟩ i b hi
    subst e ps
    cases i with
    | zero => simp at hi; subst hi; simp [Heap.union, Heap.singleton]
    | succ i =>
      have := ih _ _ pt i b (by simpa using hi)
      have e : p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [e] at this
      have n : (Heap.singleton p c).phys (p + BitVec.ofNat 64 (i+1)) = none := by
        rcases d.1 (p + BitVec.ofNat 64 (i+1)) with h | h | ⟨_, _, h⟩
        · exact h
        · rw [this] at h; cases h
        · rw [this] at h; cases h
      simp [Heap.union, n, this]

theorem shows_suffix (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat) :
    Shows (p ↦ₛ bs) (p + BitVec.ofNat 64 k) (bs.drop k) := by
  refine shows_of_phys _ _ _ (fun h hh i b hi => ?_)
  rw [List.getElem?_drop] at hi
  have := pts_phys bs p h hh (k+i) b hi
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
#print axioms shows_suffix
