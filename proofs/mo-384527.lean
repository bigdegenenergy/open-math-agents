import OMAStatements.S_mo_384527
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_384527

theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  ext z
  change (∀ i, MvPolynomial.eval z (P i) = 0) ↔
    MvPolynomial.eval z (∑ i, (P i) ^ 2) = 0
  rw [MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]
