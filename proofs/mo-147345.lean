import OMAStatements.S_mo_147345

open OMA.S_mo_147345
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hcol hp heq t
  have hmass (s : ℝ) : HasDerivAt (fun u : ℝ => ∑ i : Fin n, p u i) 0 s := by
    have hs (i : Fin n) : HasDerivAt (fun u => p u i) (H.mulVec (p s) i) s := by
      rw [← heq s i]
      exact (hp i s).hasDerivAt
    have hzero : ∑ i : Fin n, H.mulVec (p s) i = 0 := by
      simp_rw [Matrix.mulVec_apply, dotProduct, Matrix.row]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
    rw [← hzero]
    exact HasDerivAt.fun_sum (fun i _ => hs i)
  exact is_const_of_deriv_eq_zero (fun s => (hmass s).differentiableAt)
    (fun s => (hmass s).deriv) t 0
