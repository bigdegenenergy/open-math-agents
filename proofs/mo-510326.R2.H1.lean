import OMAReductions.R_mo_510326_R2

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_510326_R2.H1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.exp 2))
  refine ⟨max N 3, ?_⟩
  intro n hn _ hΩ
  have hNn : N < n := lt_of_le_of_lt (le_max_left N 3) hn
  have h3n : 3 < n := lt_of_le_of_lt (le_max_right N 3) hn
  have hNm : N ≤ n - 1 := by omega
  have hm : Real.exp (Real.exp 2) < ((n - 1 : ℕ) : ℝ) :=
    hN.trans_le (by exact_mod_cast hNm)
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := (Real.exp_pos _).trans hm
  have hlog : Real.exp 2 < Real.log ((n - 1 : ℕ) : ℝ) :=
    (Real.lt_log_iff_exp_lt hpos).2 hm
  have hloglog : (2 : ℝ) < Real.log (Real.log ((n - 1 : ℕ) : ℝ)) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hlog)).2 hlog
  exact ⟨by omega, lt_of_le_of_lt (by exact_mod_cast hΩ) hloglog⟩
