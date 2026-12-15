import OMAStatements.S_mo_256770

open OMA.S_mo_256770
open scoped BigOperators

namespace OMA.P_mo_256770

variable {N : ℕ}

lemma memC {x y : Fin N → Bool} {k : ℕ} :
    y ∈ cylinder k x ↔ ∀ i : Fin N, i.val < k → y i = x i := by
  simp [cylinder]

lemma selfC (k : ℕ) (x : Fin N → Bool) : x ∈ cylinder k x :=
  memC.mpr fun _ _ => rfl

lemma eqC {x y : Fin N → Bool} {j k : ℕ} (hy : y ∈ cylinder k x) (hj : j ≤ k) :
    cylinder j y = cylinder j x := by
  ext z
  simp only [memC]
  exact ⟨fun h i hi => (h i hi).trans (memC.mp hy i (lt_of_lt_of_le hi hj)),
    fun h i hi => (h i hi).trans (memC.mp hy i (lt_of_lt_of_le hi hj)).symm⟩

lemma lastC (x : Fin N → Bool) : cylinder N x = {x} := by
  ext y
  simp only [memC, Finset.mem_singleton]
  exact ⟨fun h => funext fun i => h i i.isLt, fun h => h ▸ fun _ _ => rfl⟩

lemma cardC (x : Fin N → Bool) {k : ℕ} (hk : k < N) :
    (cylinder k x).card ≤ 2 * (cylinder (k + 1) x).card := by
  classical
  let i : Fin N := ⟨k, hk⟩
  let F := fun (y : Fin N → Bool) => (y i, fun j => if j = i then x j else y j)
  have H : (cylinder k x).card ≤ ((Finset.univ : Finset Bool) ×ˢ cylinder (k + 1) x).card := by
    apply Finset.card_le_card_of_injOn F
    · intro y hy
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, memC.mpr ?_⟩
      intro j hj
      change (if j = i then x j else y j) = x j
      split
      · rfl
      · exact memC.mp hy j (by
          have hn : j.val ≠ k := fun he => ‹j ≠ i› (Fin.ext he)
          omega)
    · intro y _ z _ h
      funext j
      by_cases hj : j = i
      · subst j
        exact congrArg Prod.fst h
      · simpa [F, hj] using congrArg (fun p : Bool × (Fin N → Bool) => p.2 j) h
  simpa [Finset.card_product] using H

lemma stopFacts (f : (Fin N → Bool) → ℝ) (l : ℝ) (x : Fin N → Bool) :
    let t := stoppingTime f l x
    (t ≤ N → l < condExp (fun y => |f y|) t x) ∧
      ∀ j < t, j ≤ N → condExp (fun y => |f y|) j x ≤ l := by
  classical
  dsimp [stoppingTime]
  split
  · rename_i h
    exact ⟨fun _ => (Nat.find_spec h).2,
      fun j hj hjN => le_of_not_gt fun hh => Nat.find_min h hj ⟨hjN, hh⟩⟩
  · rename_i h
    exact ⟨fun hN => by omega, fun j _ hjN => le_of_not_gt fun hh => h ⟨j, hjN, hh⟩⟩

lemma sumAverage {α : Type*} [Fintype α] (C : α → Finset α)
    (hs : ∀ x, x ∈ C x) (he : ∀ x y, y ∈ C x → C y = C x) (f : α → ℝ) :
    (∑ x, (∑ y ∈ C x, f y) / (C x).card) = ∑ y, f y := by
  classical
  have hm (x y : α) : y ∈ C x ↔ x ∈ C y := by
    constructor
    · intro h
      rw [he x y h]
      exact hs x
    · intro h
      rw [he y x h]
      exact hs y
  calc
    _ = ∑ x, ∑ y, if y ∈ C x then f y / ((C x).card : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
      simp [div_eq_mul_inv]
    _ = ∑ y, ∑ x, if x ∈ C y then f y / ((C y).card : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : y ∈ C x
      · rw [if_pos h, if_pos ((hm x y).mp h), he x y h]
      · rw [if_neg h, if_neg (fun hn => h ((hm x y).mpr hn))]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have hp : ((C y).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨y, hs y⟩).ne'
      rw [← Finset.sum_filter]
      simp [div_eq_mul_inv, mul_comm]
      field_simp [hp]

end OMA.P_mo_256770

open OMA.P_mo_256770

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_256770.main := by
  classical
  intro N f l hl hmean
  dsimp only
  let a := fun x => |f x|
  let t := stoppingTime f l
  let k := fun x => min (t x) N
  let C := fun x => cylinder (k x) x
  let A := fun h x => condExp h (k x) x
  let B := Finset.univ.filter fun x => t x ≤ N
  change (∀ x, f x = A f x + (f x - A f x)) ∧
    (∀ x, |A f x| ≤ 2 * l) ∧ (∀ x, x ∉ B → f x - A f x = 0) ∧
    l * ((B.card : ℝ) / _) ≤ expectation a ∧
    (∀ x ∈ B, condExp (fun y => f y - A f y) (t x) x = 0) ∧
    expectation (fun x => |A f x|) ≤ expectation a ∧
    expectation (fun x => |f x - A f x|) ≤ 2 * expectation a
  have ht (x) : (t x ≤ N → l < condExp a (t x) x) ∧
      ∀ j < t x, j ≤ N → condExp a j x ≤ l := stopFacts f l x
  have hs (x) : x ∈ C x := selfC _ _
  have hp (x) : 0 < ((C x).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hs x⟩
  have hk (x y) (hy : y ∈ C x) : k y = k x := by
    by_cases hx : t x ≤ N
    · have hxk : k x = t x := min_eq_left hx
      have hEq (j) (hj : j ≤ t x) : condExp a j y = condExp a j x := by
        unfold condExp
        rw [eqC hy (hxk.symm ▸ hj)]
      have hit : l < condExp a (t x) y := (hEq _ le_rfl).symm ▸ (ht x).1 hx
      have hyx : t y ≤ t x := by
        by_contra! h
        exact (not_lt_of_ge ((ht y).2 _ h hx)) hit
      have hxy : t x ≤ t y := by
        by_contra! h
        exact (not_lt_of_ge ((ht x).2 _ h (hyx.trans hx)))
          ((hEq _ hyx) ▸ (ht y).1 (hyx.trans hx))
      exact congrArg (fun n => min n N) (le_antisymm hyx hxy)
    · have hxk : k x = N := min_eq_right (by omega)
      have hy' : y ∈ cylinder N x := by simpa only [C, hxk] using hy
      rw [lastC, Finset.mem_singleton] at hy'
      rw [hy']
  have he (x y) (hy : y ∈ C x) : C y = C x := by
    change cylinder (k y) y = cylinder (k x) x
    rw [hk x y hy]
    exact eqC hy le_rfl
  have hA (h) (x y) (hy : y ∈ C x) : A h y = A h x := by
    change (∑ z ∈ C y, h z) / ((C y).card : ℝ) = (∑ z ∈ C x, h z) / ((C x).card : ℝ)
    rw [he x y hy]
  have habs (x) : |A f x| ≤ A a x := by
    exact (abs_div (∑ y ∈ C x, f y) _).le.trans (by
      rw [abs_of_nonneg (hp x).le]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f (C x)) (hp x).le)
  have hmass : (∑ x, A a x) = ∑ x, a x := sumAverage C hs he a
  have hgood : (∑ x, |A f x|) ≤ ∑ x, a x :=
    (Finset.sum_le_sum fun x _ => habs x).trans hmass.le
  have hzero (x) (hn : ¬ t x ≤ N) : A f x = f x := by
    have hkn : k x = N := min_eq_right (by omega)
    simp [A, condExp, hkn, lastC]
  refine ⟨fun x => by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply (habs x).trans
    by_cases hx : t x ≤ N
    · have hpos : t x ≠ 0 := by
        intro hz
        have h := (ht x).1 hx
        rw [hz] at h
        exact (not_lt_of_ge hmean) (by
          simpa [a, condExp, expectation, cylinder] using h)
      let j := t x - 1
      have hj : j + 1 = t x := by omega
      have hjN : j < N := by omega
      have hprev := (ht x).2 j (by omega) hjN.le
      have hsub : C x ⊆ cylinder j x := fun y hy =>
        memC.mpr fun i hi => memC.mp hy i (by
          have hkm : k x = t x := min_eq_left hx
          omega)
      have hc : ((cylinder j x).card : ℝ) ≤ 2 * (C x).card := by
        have h := cardC x hjN
        rw [hj, ← min_eq_left hx] at h
        exact_mod_cast h
      have hpp : 0 < ((cylinder j x).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨x, selfC j x⟩
      apply (div_le_iff₀ (hp x)).mpr
      calc
        (∑ y ∈ C x, a y) ≤ ∑ y ∈ cylinder j x, a y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => abs_nonneg (f y)
        _ ≤ l * (cylinder j x).card := (div_le_iff₀ hpp).mp hprev
        _ ≤ (2 * l) * (C x).card := by nlinarith
    · have hkn : k x = N := min_eq_right (by omega)
      have h := (ht x).2 N (by omega) le_rfl
      exact (show A a x ≤ l by simpa [A, hkn] using h).trans (by linarith)
  · intro x hx
    rw [hzero x (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), sub_self]
  · have hw : (∑ x ∈ B, l) ≤ ∑ x, a x := by
      calc
        _ ≤ ∑ x ∈ B, A a x := Finset.sum_le_sum fun x hx => by
          have h : t x ≤ N := (Finset.mem_filter.mp hx).2
          simpa [A, k, min_eq_left h] using ((ht x).1 h).le
        _ ≤ ∑ x, A a x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
          div_nonneg (Finset.sum_nonneg fun y _ => abs_nonneg (f y)) (hp x).le
        _ = _ := hmass
    rw [expectation, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hw) (by positivity)
  · intro x hx
    have h : t x ≤ N := (Finset.mem_filter.mp hx).2
    have hcx : cylinder (t x) x = C x := by simp [C, k, min_eq_left h]
    unfold condExp
    rw [hcx, Finset.sum_sub_distrib]
    have hs' : (∑ y ∈ C x, A f y) = (C x).card * A f x := by
      calc
        _ = ∑ _y ∈ C x, A f x := Finset.sum_congr rfl fun y hy => hA f x y hy
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hs', sub_eq_zero.mpr ?_, zero_div]
    change (∑ y ∈ C x, f y) = ((C x).card : ℝ) * ((∑ y ∈ C x, f y) / (C x).card)
    field_simp [(hp x).ne']
  · exact div_le_div_of_nonneg_right hgood (by positivity)
  · unfold expectation
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ x, (a x + |A f x|) := Finset.sum_le_sum fun x _ => abs_sub _ _
      _ ≤ 2 * ∑ x, a x := by rw [Finset.sum_add_distrib]; linarith
