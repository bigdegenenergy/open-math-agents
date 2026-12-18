import OMAStatements.S_mo_374371
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open OMA.S_mo_374371

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  simp only [Finset.esymm_map_val]
  constructor
  · intro h i
    by_contra! hi
    have expand :
        (∏ k, (x k + -x i)) =
          ∑ j ∈ Finset.range (n + 1),
            (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ k ∈ s, x k) *
              (-x i) ^ (n - j) := by
      rw [Finset.prod_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ s),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hs).2]
    have positive : 0 < ∏ k, (x k + -x i) := by
      rw [expand]
      apply Finset.sum_pos'
      · intro j hj
        apply mul_nonneg _ (pow_nonneg (neg_nonneg.mpr hi.le) _)
        by_cases hj0 : j = 0
        · subst j
          simp [Finset.powersetCard_zero]
        · exact h j (by omega) (by have := Finset.mem_range.mp hj; omega)
      · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
        simpa [Finset.powersetCard_zero] using pow_pos (neg_pos.mpr hi) n
    have zero : (∏ k, (x k + -x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (add_neg_cancel (x i))
    exact (ne_of_gt positive) zero
  · intro h j _ _
    exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => h i
