import OMAStatements.S_mo_508336
import Mathlib

namespace OMA.R_mo_508336_R2

open OMA.S_mo_508336 (cyclicGraph)
open SimpleGraph

-- Credit: @bigdegenenergy.

/-- The translation-invariant case, with its finite-size error made explicit. -/
def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (A : Finset (ZMod N)) (G : SimpleGraph (Fin 3 × ZMod N)),
    G ≤ cyclicGraph A → (cycleGraph 4).Free G →
    (∀ (u v : Fin 3 × ZMod N) (t : ZMod N), G.Adj u v →
      G.Adj (u.1, u.2 + t) (v.1, v.2 + t)) →
    G.edgeSet.ncard ≤ N * (A.card + 1)

/-- The open remainder: some translation takes a retained edge to a missing edge.
Normalize the edge count by `N * n`, the size of one half of the host. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧
    ∀ (n N : ℕ), m ≤ n → n < N →
    ∀ (A : Finset (ZMod N)), A.card = n →
    ∀ (G : SimpleGraph (Fin 3 × ZMod N)), G ≤ cyclicGraph A → (cycleGraph 4).Free G →
    (∃ (u v : Fin 3 × ZMod N) (t : ZMod N), G.Adj u v ∧
      ¬ G.Adj (u.1, u.2 + t) (v.1, v.2 + t)) →
    (G.edgeSet.ncard : ℝ) ≤ (1 + δ) * ((N : ℝ) * (n : ℝ))

section Counting

private lemma upper_adj {N : ℕ} (A : Finset (ZMod N)) (x a : ZMod N) :
    (cyclicGraph A).Adj (2, x + a) (1, x) ↔ a ∈ A := by
  simp [cyclicGraph, SimpleGraph.fromRel_adj, Prod.mk.injEq, sub_eq_iff_eq_add, eq_comm (a := x)]

private lemma lower_adj {N : ℕ} (A : Finset (ZMod N)) (x a : ZMod N) :
    (cyclicGraph A).Adj (0, x - a) (1, x) ↔ a ∈ A := by
  simp [cyclicGraph, SimpleGraph.fromRel_adj, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, he⟩
    have hab : a = b := add_left_cancel ((sub_add_cancel x a).trans he)
    rwa [hab]
  · intro ha
    exact ⟨a, ha, (sub_add_cancel x a).symm⟩

private lemma edge_count {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {G : SimpleGraph (Fin 3 × ZMod N)} (hle : G ≤ cyclicGraph A)
    (B C : Finset (ZMod N))
    (hB : ∀ x a, G.Adj (2, x + a) (1, x) ↔ a ∈ B)
    (hC : ∀ x a, G.Adj (0, x - a) (1, x) ↔ a ∈ C) :
    G.edgeSet.ncard = N * (B.card + C.card) := by
  let f : ZMod N × ZMod N → Sym2 (Fin 3 × ZMod N) :=
    fun p => s((2, p.1 + p.2), (1, p.1))
  let g : ZMod N × ZMod N → Sym2 (Fin 3 × ZMod N) :=
    fun p => s((0, p.1 - p.2), (1, p.1))
  let S : Set (Sym2 (Fin 3 × ZMod N)) := f '' (Set.univ ×ˢ (B : Set (ZMod N)))
  let T : Set (Sym2 (Fin 3 × ZMod N)) := g '' (Set.univ ×ˢ (C : Set (ZMod N)))
  have hf : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hab, hxy⟩ | ⟨hbad, _⟩
    · have he : x = y := congrArg Prod.snd hxy
      subst y
      exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd hab))
    · exact ((by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst hbad)).elim
  have hg : Function.Injective g := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hab, hxy⟩ | ⟨hbad, _⟩
    · have he : x = y := congrArg Prod.snd hxy
      subst y
      exact Prod.ext rfl (sub_right_injective (congrArg Prod.snd hab))
    · exact ((by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst hbad)).elim
  have hdisj : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro e ⟨⟨x, a⟩, _, rfl⟩ ⟨⟨y, b⟩, _, h⟩
    rcases Sym2.eq_iff.mp h with ⟨hbad, _⟩ | ⟨hbad, _⟩
    · exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst hbad)
    · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst hbad)
  have horient (u v : Fin 3 × ZMod N) (h : G.Adj u v) (hv : v.1 = 1)
      (hu : (u.1 = 2 ∧ ∃ a ∈ A, v.2 = u.2 - a) ∨
        (u.1 = 0 ∧ ∃ a ∈ A, v.2 = u.2 + a)) : s(u, v) ∈ S ∪ T := by
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    change j = 1 at hv
    subst j
    rcases hu with ⟨hi, a, _, ha⟩ | ⟨hi, a, _, ha⟩
    · change i = 2 at hi
      subst i
      have hx : y + a = x := (eq_sub_iff_add_eq.mp ha)
      apply Or.inl
      refine ⟨(y, a), ⟨Set.mem_univ _, (hB y a).mp ?_⟩, ?_⟩
      · simpa only [hx] using h
      · simp [f, hx]
    · change i = 0 at hi
      subst i
      have hx : y - a = x := sub_eq_iff_eq_add.mpr ha
      apply Or.inr
      refine ⟨(y, a), ⟨Set.mem_univ _, (hC y a).mp ?_⟩, ?_⟩
      · simpa only [hx] using h
      · simp [g, hx]
  have hedge : G.edgeSet = S ∪ T := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    constructor
    · intro he
      have h : G.Adj u v := he
      have hamb := hle h
      rw [cyclicGraph, SimpleGraph.fromRel_adj] at hamb
      rcases hamb.2 with ⟨hv, hu⟩ | ⟨hu, hv⟩
      · exact horient u v h hv hu
      · simpa only [Sym2.eq_swap] using horient v u h.symm hu hv
    · rintro (⟨⟨x, a⟩, hx, he⟩ | ⟨⟨x, a⟩, hx, he⟩)
      · rw [← he]
        exact (hB x a).mpr hx.2
      · rw [← he]
        exact (hC x a).mpr hx.2
  rw [hedge, Set.ncard_union_eq hdisj]
  dsimp only [S, T]
  rw [Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg]
  simp [Set.ncard_prod, Nat.card_eq_fintype_card, ZMod.card, Nat.mul_add]

private lemma four_cycle {V : Type*} {G : SimpleGraph V} {p q r s : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s) (hsp : G.Adj s p)
    (hpr : p ≠ r) (hqs : q ≠ s) : ¬ (cycleGraph 4).Free G := by
  have hpq' := hpq.symm
  have hqr' := hqr.symm
  have hrs' := hrs.symm
  have hsp' := hsp.symm
  have n₁ := hpq.ne
  have n₂ := hqr.ne
  have n₃ := hrs.ne
  have n₄ := hsp.ne
  let f : Fin 4 → V := ![p, q, r, s]
  intro hfree
  apply hfree
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | (simp [f]; assumption) | (exfalso; revert h; decide)
  · change Function.Injective f
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]

/-- Two shared offsets give a cross-layer square, so there is at most one. -/
theorem translationInvariantBound : H1 := by
  classical
  intro N hN A G hle hfree htrans
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let B := A.filter (fun a => G.Adj (2, a) (1, 0))
  let C := A.filter (fun a => G.Adj (0, -a) (1, 0))
  have hB (x a : ZMod N) : G.Adj (2, x + a) (1, x) ↔ a ∈ B := by
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨(upper_adj A x a).mp (hle h), by
        simpa [add_comm x a, add_assoc] using htrans _ _ (-x) h⟩
    · intro h
      have hb := (Finset.mem_filter.mp h).2
      simpa [add_comm x a] using htrans _ _ x hb
  have hC (x a : ZMod N) : G.Adj (0, x - a) (1, x) ↔ a ∈ C := by
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨(lower_adj A x a).mp (hle h), by
        simpa [sub_eq_add_neg, add_comm x (-a), add_assoc] using htrans _ _ (-x) h⟩
    · intro h
      have hc := (Finset.mem_filter.mp h).2
      simpa [sub_eq_add_neg, add_comm x (-a)] using htrans _ _ x hc
  have hinter : (B ∩ C).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    obtain ⟨haB, haC⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbB, hbC⟩ := Finset.mem_inter.mp hb
    have e₁ : G.Adj (2, a + b) (1, a) := (hB a b).mpr hbB
    have e₂ : G.Adj (0, 0) (1, a) := by simpa using (hC a a).mpr haC
    have e₃ : G.Adj (0, 0) (1, b) := by simpa using (hC b b).mpr hbC
    have e₄ : G.Adj (2, a + b) (1, b) := by simpa [add_comm] using (hB b a).mpr haB
    exact four_cycle e₁ e₂.symm e₃ e₄.symm
      (fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.snd h)) hfree
  have hunion : (B ∪ C).card ≤ A.card := Finset.card_le_card <|
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [edge_count hle B C hB hC]
  apply Nat.mul_le_mul_left
  have hsum := Finset.card_inter_add_card_union B C
  omega

private lemma host_count {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    (cyclicGraph A).edgeSet.ncard = N * (A.card + A.card) :=
  edge_count le_rfl A A (upper_adj A) (lower_adj A)

end Counting

theorem main : H1 → H2 → type_of% @OMA.S_mo_508336.main := by
  classical
  intro h₁ h₂ ε hε
  obtain ⟨m, hm, hrest⟩ := h₂ (2 * ε) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨max m k, hm.trans_le (le_max_left _ _), ?_⟩
  intro n N hn hN A hA G hle hfree
  letI : NeZero N := ⟨by omega⟩
  rw [host_count A, hA]
  push_cast
  by_cases ht : ∀ (u v : Fin 3 × ZMod N) (t : ZMod N), G.Adj u v →
    G.Adj (u.1, u.2 + t) (v.1, v.2 + t)
  · have hh := h₁ N (by omega) A G hle hfree ht
    rw [hA] at hh
    have hh' : (G.edgeSet.ncard : ℝ) ≤ (N : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hh
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right m k).trans hn
    have he : 1 ≤ (n : ℝ) * (2 * ε) :=
      le_of_lt ((div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp (hk.trans_le hkn))
    calc
      _ ≤ (N : ℝ) * ((n : ℝ) + 1) := hh'
      _ ≤ (N : ℝ) * ((n : ℝ) + (n : ℝ) * (2 * ε)) := by gcongr
      _ = _ := by ring
  · push Not at ht
    calc
      _ ≤ (1 + 2 * ε) * ((N : ℝ) * (n : ℝ)) :=
        hrest n N ((le_max_left m k).trans hn) hN A hA G hle hfree ht
      _ = _ := by ring

end OMA.R_mo_508336_R2
