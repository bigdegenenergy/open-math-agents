import OMAStatements.S_mo_470112
import Mathlib

open OMA.S_mo_470112

namespace OMA.P_mo_470112

variable {P : IndexedPreorder}

theorem tr {x y z : Nat} (h : P.lt x y) (k : P.lt y z) : P.lt x z :=
  ⟨P.le_trans x y z h.1 k.1, fun l => h.2 (P.le_trans y z x k.1 l)⟩

theorem spread {R : Nat → Nat → Prop} (t : ∀ {i j k}, R i j → R j k → R i k)
    (s : ∀ i, R i (i+1)) (i j : Nat) (h : i < j) : R i j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · exact e ▸ s j
    · exact t (ih i (by omega)) (s j)

theorem structureGap (P : IndexedPreorder) (c d : Nat → Nat) (g : IsGap P c d) :
    ((∀ i j, i < j → P.lt (c i) (c j)) ∧
     (∀ i j, i < j → P.lt (d j) (d i)) ∧ (∀ i j, P.lt (c i) (d j))) ∧
    (∀ a b, P.lt a (c 0) → P.lt (d 0) b → IsIntervalGap P a b c d) ∧
    (∀ a b (f : Nat → Nat), IsIntervalGap P a b c d →
      (∀ i, f i < f (i+1)) → IsIntervalGap P a b (fun i => c (f i)) (fun i => d (f i))) ∧
    (¬ ∃ e, ∀ n, ∃ i, n ≤ i ∧ P.lt (c i) e ∧ P.lt e (d i)) := by
  have hc := spread (R := fun i j => P.lt (c i) (c j)) (fun h k => tr h k) (fun i => (g.1 i).1)
  have hd := spread (R := fun i j => P.lt (d j) (d i)) (fun h k => tr k h) (fun i => (g.1 i).2.2)
  have diag i := tr (g.1 i).1 (tr (g.1 i).2.1 (g.1 i).2.2)
  have weaken {i j e : Nat} (h : i ≤ j) (l : P.lt (c j) e) (r : P.lt e (d j)) :
      P.lt (c i) e ∧ P.lt e (d i) := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact ⟨tr (hc _ _ h) l, tr r (hd _ _ h)⟩
    · exact ⟨l, r⟩
  refine ⟨⟨hc, hd, ?_⟩, ?_, ?_, ?_⟩
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact tr (hc _ _ h) (diag j)
    · exact diag i
    · exact tr (diag i) (hd _ _ h)
  · intro a b ha hb
    refine ⟨g, fun i => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨ha, hb⟩
    · exact ⟨tr ha (hc _ _ hi), tr (hd _ _ hi) hb⟩
  · intro a b f hab hf
    refine ⟨⟨fun i => ⟨hc _ _ (hf i), diag _, hd _ _ (hf i)⟩, ?_⟩, fun i => hab.2 (f i)⟩
    rintro ⟨e, he⟩
    have hle (i : Nat) : i ≤ f i := by
      induction i with
      | zero => omega
      | succ i ih => have := hf i; omega
    exact g.2 ⟨e, fun i => weaken (hle i) (he i).1 (he i).2⟩
  · rintro ⟨e, he⟩
    exact g.2 ⟨e, fun n => by obtain ⟨i, hi, hl, hr⟩ := he n; exact weaken hi hl hr⟩

theorem gaps (P : EffectiveDensePreorder) (a b : Nat) (h : P.lt a b) :
    ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d := by
  classical
  let I := {p : Nat × Nat // P.lt p.1 p.2}
  have step (i : Nat) (p : I) : ∃ q : I, P.lt p.1.1 q.1.1 ∧ P.lt q.1.2 p.1.2 ∧
      ¬ (P.lt q.1.1 i ∧ P.lt i q.1.2) := by
    obtain ⟨hl, hr⟩ := P.mid_spec _ _ p.2
    by_cases hi : P.lt (P.mid p.1.1 p.1.2) i
    · obtain ⟨hu, hv⟩ := P.mid_spec _ _ hl
      exact ⟨⟨(_, _), hv⟩, hu, hr, fun k => hi.2 k.2.1⟩
    · obtain ⟨hu, hv⟩ := P.mid_spec _ _ hr
      exact ⟨⟨(_, _), hu⟩, hl, hv, fun k => hi k.1⟩
  let s : Nat → I := Nat.rec ⟨(a,b), h⟩ (fun i p => Classical.choose (step i p))
  have hs (i : Nat) : P.lt (s i).1.1 (s (i+1)).1.1 ∧ P.lt (s (i+1)).1.2 (s i).1.2 ∧
      ¬ (P.lt (s (i+1)).1.1 i ∧ P.lt i (s (i+1)).1.2) :=
    Classical.choose_spec (step i (s i))
  refine ⟨fun i => (s (i+1)).1.1, fun i => (s (i+1)).1.2,
    ⟨⟨fun i => ⟨(hs (i+1)).1, (s (i+2)).2, (hs (i+1)).2.1⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨e, he⟩
    exact (hs e).2.2 (he e)
  · intro i
    induction i with
    | zero => exact ⟨(hs 0).1, (hs 0).2.1⟩
    | succ i ih => exact ⟨tr ih.1 (hs (i+1)).1, tr (hs (i+1)).2.1 ih.2⟩

theorem top (P : IndexedPreorder) (a : Nat) (L : List Nat)
    (ha : ∀ x ∈ L, P.le a x) (hc : IsChain P (fun x => x ∈ L)) :
    ∃ x, (x = a ∨ x ∈ L) ∧ ∀ y ∈ L, P.le y x := by
  induction L with
  | nil => exact ⟨a, Or.inl rfl, by simp⟩
  | cons z L ih =>
    have mem {x : Nat} (hx : x ∈ L) : x ∈ z :: L := List.mem_cons_of_mem _ hx
    obtain ⟨x, hx, hu⟩ := ih (fun x hx => ha x (mem hx)) (fun x y hx hy => hc x y (mem hx) (mem hy))
    have hz : P.comp z x := hx.elim (fun e => Or.inr (e ▸ ha z (by simp))) (fun hm => hc z x (by simp) (mem hm))
    rcases hz with hz | hz
    · exact ⟨x, hx.imp_right mem, fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hz) (hu y)⟩
    · exact ⟨z, Or.inr (by simp), fun y hy =>
        (List.mem_cons.mp hy).elim (fun e => e ▸ P.le_refl z) (fun hm => P.le_trans _ _ _ (hu y hm) hz)⟩

theorem finiteChain (P : IndexedPreorder) (den : IsDense P) (a b : Nat) (hab : P.lt a b) :
    ¬ ∃ L : List Nat, IsMaximalIntervalChain P a b (fun x => x ∈ L) := by
  rintro ⟨L, ⟨bounds, chain⟩, maximal⟩
  obtain ⟨x, hx, hu⟩ := top P a L (fun y hy => (bounds y hy).1.1) chain
  obtain ⟨e, he, eb⟩ := den x b (hx.elim (fun h => h.symm ▸ hab) (fun hm => (bounds x hm).2))
  have ae : P.lt a e := hx.elim (fun h => h ▸ he) (fun hm => tr (bounds x hm).1 he)
  obtain ⟨y, hy, eqv⟩ := maximal e ae eb (fun y hy => Or.inl (P.le_trans _ _ _ (hu y hy) he.1))
  exact he.2 (P.le_trans _ _ _ eqv.2 (hu y hy))

theorem maximalRel (R : Nat → Nat → Prop) (refl : ∀ x, R x x)
    (sym : ∀ {x y}, R x y → R y x) (a : Nat) :
    ∃ C : Nat → Bool, C a = true ∧ (∀ x y, C x = true → C y = true → R x y) ∧
      ∀ e, (∀ x, C x = true → R x e) → C e = true := by
  classical
  let F : Set (Set Nat) := {s | ∀ x y, x ∈ s → y ∈ s → R x y}
  have ha : ({a} : Set Nat) ∈ F := by simpa [F] using refl a
  have upper (c : Set (Set Nat)) (hc : c ⊆ F) (hch : _root_.IsChain (· ⊆ ·) c) :
      ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    refine ⟨⋃₀ c, ?_, fun s hs x hx => Set.mem_sUnion_of_mem hx hs⟩
    intro x y hx hy
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp hy
    exact (hch.total hs ht).elim (fun h => hc ht x y (h hxs) hyt) (fun h => hc hs x y hxs (h hyt))
  obtain ⟨S, hsub, hm⟩ := zorn_subset_nonempty F (fun c hc hch _ => upper c hc hch) {a} ha
  refine ⟨fun x => decide (x ∈ S), ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨hsub (by simp), hm.1, fun e he => hm.mem_of_prop_insert ?_⟩
  intro x y hx hy
  rcases Set.mem_insert_iff.mp hx with hxe | hx' <;> rcases Set.mem_insert_iff.mp hy with hye | hy'
  · rw [hxe, hye]; exact refl _
  · rw [hxe]; exact sym (he _ hy')
  · rw [hye]; exact he _ hx'
  · exact hm.1 _ _ hx' hy'

theorem chains (P : IndexedPreorder) (a : Nat) :
    (∃ C : Nat → Bool, C a = true ∧ IsMaximalChain P (fun x => C x = true)) ∧
    (∃ A : Nat → Bool, A a = true ∧ IsMaximalAntichain P (fun x => A x = true)) := by
  have cs {x y : Nat} : P.comp x y → P.comp y x := Or.symm
  obtain ⟨C, ca, hc, mc⟩ := maximalRel P.comp (fun x => Or.inl (P.le_refl x)) (fun h => cs h) a
  obtain ⟨A, aa, ha, ma⟩ := maximalRel (fun x y => P.comp x y → P.equiv x y)
    (fun x _ => ⟨P.le_refl x, P.le_refl x⟩) (fun h k => (h (cs k)).symm) a
  refine ⟨⟨C, ca, hc, fun e he => ⟨e, mc e he, P.le_refl e, P.le_refl e⟩⟩,
    ⟨A, aa, ha, fun e => ?_⟩⟩
  by_contra! hn
  exact hn e (ma e (fun x hx h => (hn x hx h).elim)) (Or.inl (P.le_refl e))

theorem nontrivial (P : IndexedPreorder) (S : Nat → Prop) (a b : Nat)
    (h : IsMaximalAntichain P S) (ha : S a) (hb : ¬ P.comp a b) :
    ∃ y, S y ∧ ¬ P.equiv a y ∧ ¬ P.comp a y := by
  obtain ⟨y, hy, hyb⟩ := h.2 b
  have ne : ¬ P.equiv a y := fun e => hb
    (hyb.elim (fun l => Or.inl (P.le_trans _ _ _ e.1 l)) (fun l => Or.inr (P.le_trans _ _ _ l e.2)))
  exact ⟨y, hy, ne, fun k => ne (h.1 a y ha hy k)⟩

abbrev Code := Bool × ℚ × Bool

def point (n : Nat) : Code := (Encodable.decode n).getD (false, 0, false)

@[simp] theorem point_encode (p : Code) : point (Encodable.encode p) = p := by simp [point]

def rel (x y : Nat) : Prop := (point x).1 = (point y).1 ∧ (point x).2.1 ≤ (point y).2.1

def concrete : EffectiveDensePreorder where
  le := rel
  le_refl x := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  leBool x y := decide ((point x).1 = (point y).1 ∧ (point x).2.1 ≤ (point y).2.1)
  leBool_iff x y := by simp only [rel, decide_eq_true_eq]
  mid x y := Encodable.encode ((point x).1, ((point x).2.1 + (point y).2.1) / 2, false)
  mid_spec x y h := by
    change rel x y ∧ ¬ rel y x at h
    have hxy : (point x).2.1 < (point y).2.1 :=
      lt_of_not_ge (fun k => h.2 ⟨h.1.1.symm, k⟩)
    change (rel x _ ∧ ¬ rel _ x) ∧ (rel _ y ∧ ¬ rel y _)
    simp only [rel, point_encode]
    exact ⟨⟨⟨trivial, by linarith⟩, fun k => by linarith [k.2]⟩,
      ⟨⟨h.1.1, by linarith⟩, fun k => by linarith [k.2]⟩⟩

end OMA.P_mo_470112

open OMA.P_mo_470112

theorem OMA.solution : type_of% @OMA.S_mo_470112.main := by
  refine ⟨structureGap, gaps, finiteChain, fun P => chains P.toIndexedPreorder, nontrivial, concrete, ?_⟩
  let a := Encodable.encode ((false, 0, false) : Code)
  let b := Encodable.encode ((true, 0, false) : Code)
  let c := Encodable.encode ((false, 0, true) : Code)
  let d := Encodable.encode ((false, 1, false) : Code)
  have nc : ¬ concrete.comp a b := by
    change ¬ (rel a b ∨ rel b a)
    simp only [rel, a, b, point_encode]
    decide
  have ne : a ≠ c := by
    intro h
    have k := Encodable.encode_injective h
    simpa [a, c] using congrArg (fun p : Code => p.2.2) k
  have ad : concrete.lt a d := by
    change rel a d ∧ ¬ rel d a
    simp only [rel, a, d, point_encode]
    decide
  obtain ⟨A, Aa, Am⟩ := (chains concrete.toIndexedPreorder a).2
  obtain ⟨y, Ay, _, ny⟩ := nontrivial concrete.toIndexedPreorder _ a b Am Aa nc
  refine ⟨⟨a, b, nc⟩, ⟨a, c, ne, ?_⟩, ⟨a, d, ad, gaps concrete a d ad⟩, ⟨A, Am, a, y, Aa, Ay, ny⟩⟩
  change rel a c ∧ rel c a
  simp only [rel, a, c, point_encode]
  decide
