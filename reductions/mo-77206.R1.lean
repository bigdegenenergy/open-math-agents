import OMAStatements.S_mo_77206
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_77206_R1
open OMA.S_mo_77206 (Exp Relations Covers Pivot Optimal)

/-- The nontrivial relation pairs admit a finite componentwise divisibility basis. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Set (Exp n × Exp n)),
    ∃ G : Finset (Exp n × Exp n), (∀ p ∈ G, p ∈ S) ∧
      ∀ q ∈ S, ∃ p ∈ G, p ≤ q

/-- Componentwise monotonicity within each class precludes infinite cost descent. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Exp n → Exp n → Prop) (c : Exp n → ℤ),
    Equivalence R → (∀ x y, R y x → x ≤ y → c x ≤ c y) →
    WellFounded (fun y x => R y x ∧ c y < c x)

lemma finite_relation_basis : H1 := by
  classical
  intro n S
  let M : Set (Exp n × Exp n) := {p | Minimal (· ∈ S) p}
  have ha : IsAntichain (· ≤ ·) M := by
    intro a ha b hb hne hab
    have ham : Minimal (· ∈ S) a := ha
    have hbm : Minimal (· ∈ S) b := hb
    exact hne (le_antisymm hab (hbm.le_of_le ham.prop hab))
  have hf := ha.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE M)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro p hp
    have hm : Minimal (· ∈ S) p := hf.mem_toFinset.mp hp
    exact hm.prop
  · intro q hq
    obtain ⟨p, hp, hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hq
    exact ⟨p, hf.mem_toFinset.mpr hm, hp⟩

lemma wellFounded_fiber_cost : H2 := by
  intro n R c hR hmono
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  have hA (i : ℕ) : R (f i) (f 0) := by
    induction i with
    | zero => exact hR.refl _
    | succ i ih => exact hR.trans (hf i).1 ih
  have hc : StrictAnti (fun i => c (f i)) := strictAnti_nat_of_succ_lt (fun i => (hf i).2)
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := Exp n)) f
  exact (not_lt_of_ge (hmono _ _ (hR.trans (hA j) (hR.symm (hA i))) hle)) (hc hij)

private lemma improving_pair {n : ℕ} {B C : Type*} [AddCancelCommMonoid B]
    [AddCommMonoid C] [LinearOrder C] [IsOrderedCancelAddMonoid C]
    (A : Exp n →+ B) (G : Finset (Exp n × Exp n)) (hG : Relations A G)
    (hdiv : ∀ x y, A x = A y → x ≠ y → ∃ p ∈ G, p.1 ≤ x ∧ p.2 ≤ y)
    (c : Exp n →+ C) (x y : Exp n) (hA : A x = A y) (hc : c y < c x) :
    ∃ p ∈ G, p.1 ≤ x ∧ p.2 ≤ y ∧ c p.2 < c p.1 := by
  have wf : WellFounded ((· < ·) : (Exp n × Exp n) → (Exp n × Exp n) → Prop) :=
    wellFounded_lt
  suffices h : ∀ q : Exp n × Exp n, A q.1 = A q.2 → c q.2 < c q.1 →
      ∃ p ∈ G, p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ c p.2 < c p.1 from h (x,y) hA hc
  intro q
  induction q using wf.induction with
  | h q ih =>
    intro hA hc
    have hne : q.1 ≠ q.2 := fun h => (ne_of_gt hc) (congrArg c h)
    obtain ⟨p, hp, hpx, hpy⟩ := hdiv q.1 q.2 hA hne
    by_cases hpc : c p.2 < c p.1
    · exact ⟨p, hp, hpx, hpy, hpc⟩
    obtain ⟨u, hu⟩ := exists_add_of_le hpx
    obtain ⟨v, hv⟩ := exists_add_of_le hpy
    have hu₀ : u ≤ q.1 := by rw [hu]; exact le_add_of_nonneg_left (bot_le : 0 ≤ p.1)
    have hv₀ : v ≤ q.2 := by rw [hv]; exact le_add_of_nonneg_left (bot_le : 0 ≤ p.2)
    have hsmall : (u, v) < q := by
      refine lt_of_le_of_ne ⟨hu₀, hv₀⟩ ?_
      intro he
      have he₁ : u = q.1 := congrArg Prod.fst he
      have he₂ : v = q.2 := congrArg Prod.snd he
      have hp₁ : p.1 = 0 := add_right_cancel (by simpa only [zero_add] using (he₁.trans hu).symm : p.1 + u = 0 + u)
      have hp₂ : p.2 = 0 := add_right_cancel (by simpa only [zero_add] using (he₂.trans hv).symm : p.2 + v = 0 + v)
      exact (hG p hp).2 (hp₁.trans hp₂.symm)
    rw [hu, hv, map_add, map_add, (hG p hp).1] at hA
    rw [hu, hv, map_add, map_add] at hc
    have huv : c v < c u := by
      by_contra! h
      exact (not_le_of_gt hc) (add_le_add (le_of_not_gt hpc) h)
    obtain ⟨r, hr, hru, hrv, hrc⟩ := ih (u,v) hsmall (add_left_cancel hA) huv
    exact ⟨r, hr, hru.trans hu₀, hrv.trans hv₀, hrc⟩

private lemma fiber_unbounded {n : ℕ} {B : Type*} [AddCancelCommMonoid B]
    (A : Exp n →+ B) (c : Exp n →+ ℤ) {d : Exp n} (hA : A d = 0) (hc : c d < 0) :
    ∀ x (k : ℤ), ∃ y, A y = A x ∧ c y < k := by
  intro x k
  obtain ⟨m, hm⟩ := exists_nat_ge (c x - k + 1)
  refine ⟨x + m • d, ?_, ?_⟩
  · rw [map_add, map_nsmul, hA, nsmul_zero, add_zero]
  · rw [map_add, map_nsmul, nsmul_eq_mul]
    have hmul : (m : ℤ) * c d ≤ (m : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_77206.main := by
  intro h1 h2 n B inst A
  constructor
  · let S : Set (Exp n × Exp n) := {p | A p.1 = A p.2 ∧ p.1 ≠ p.2}
    obtain ⟨G, hG, hdiv⟩ := h1 n S
    refine ⟨G, hG, ?_⟩
    intro C _ _ _ c x y hA hc
    apply improving_pair A G hG _ c x y hA hc
    intro u v huv hne
    obtain ⟨p, hp, hle⟩ := hdiv (u, v) ⟨huv, hne⟩
    exact ⟨p, hp, hle.1, hle.2⟩
  · intro c G hG hcov
    have hs : ∀ x y, Pivot c G x y → A y = A x ∧ c y < c x := by
      rintro x y ⟨p, hp, hc, z, rfl, rfl⟩
      constructor
      · rw [map_add, map_add, (hG p hp).1]
      · simpa only [map_add] using add_lt_add_left hc (c z)
    have ht : ∀ x, (¬ ∃ y, Pivot c G x y) ↔ Optimal A c x := by
      intro x
      constructor
      · intro hx y hA
        by_contra! hc
        obtain ⟨p, hp, hpx, hpc⟩ := hcov x y hA.symm hc
        obtain ⟨z, hz⟩ := exists_add_of_le hpx
        exact hx ⟨p.2 + z, p, hp, hpc, z, hz, rfl⟩
      · rintro hx ⟨y, hy⟩
        exact (not_le_of_gt (hs x y hy).2) (hx y (hs x y hy).1)
    refine ⟨hs, ht, ?_⟩
    by_cases hz : ∃ p ∈ G, p.1 = 0 ∧ c p.2 < 0
    · refine Or.inl ⟨hz, ?_⟩
      obtain ⟨p, hp, hp₀, hc⟩ := hz
      exact fiber_unbounded A c (by simpa [hp₀] using (hG p hp).1.symm) hc
    · have hk : ∀ d, A d = 0 → 0 ≤ c d := by
        intro d hd
        by_contra! hc
        obtain ⟨p, hp, hp₀, hpc⟩ := hcov 0 d (by simpa using hd.symm) (by simpa using hc)
        have he : p.1 = 0 := le_antisymm hp₀ (fun i => Nat.zero_le _)
        exact hz ⟨p, hp, he, by simpa [he] using hpc⟩
      have hmono : ∀ x y, A y = A x → x ≤ y → c x ≤ c y := by
        intro x y hA hle
        obtain ⟨d, rfl⟩ := exists_add_of_le hle
        rw [map_add] at hA ⊢
        have hd : A d = 0 := add_left_cancel (hA.trans (add_zero (A x)).symm)
        exact le_add_of_nonneg_right (hk d hd)
      have hEq : Equivalence (fun x y => A x = A y) :=
        ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      have wf : WellFounded (fun y x => Pivot c G x y) :=
        (h2 n (fun y x => A y = A x) c hEq hmono).mono (fun y x hp => hs x y hp)
      refine Or.inr ⟨hz, wf, ?_⟩
      intro x
      induction x using wf.induction with
      | h x ih =>
        by_cases hx : ∃ y, Pivot c G x y
        · obtain ⟨z, hxz⟩ := hx
          obtain ⟨y, hzy, hAy, hy⟩ := ih z hxz
          exact ⟨y, (Relation.ReflTransGen.single hxz).trans hzy, hAy.trans (hs x z hxz).1, hy⟩
        · exact ⟨x, Relation.ReflTransGen.refl, rfl, (ht x).mp hx⟩

end OMA.R_mo_77206_R1
