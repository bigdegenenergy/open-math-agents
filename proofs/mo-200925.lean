import OMAStatements.S_mo_200925

open OMA.S_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [div_pow, ha, Real.sq_sqrt hnR.le]
  simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR]
