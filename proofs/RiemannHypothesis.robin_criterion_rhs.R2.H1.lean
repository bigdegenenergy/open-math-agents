import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R2

-- Credit: @bigdegenenergy
open Real
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R2.H1 := by
  intro n hn hp
  have hnR : (5040 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsigma : σ 1 n = 1 + n := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)
  have hlog : 3 < log (n : ℝ) := by
    calc
      (3 : ℝ) < log ((2 : ℝ) ^ 6) := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_two_gt_d9]
      _ < log (n : ℝ) := Real.log_lt_log (by norm_num) (by norm_num; linarith)
  have hloglog : 1 < log (log (n : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (Real.exp_one_lt_three.trans hlog)
  have hexp : (3 / 2 : ℝ) < exp eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant,
      Real.add_one_le_exp eulerMascheroniConstant]
  have hnpos : 0 < (n : ℝ) := by linarith
  rw [hsigma, Nat.cast_add, Nat.cast_one]
  calc
    1 + (n : ℝ) < (3 / 2) * n := by linarith
    _ < exp eulerMascheroniConstant * n := mul_lt_mul_of_pos_right hexp hnpos
    _ = exp eulerMascheroniConstant * n * 1 := by rw [mul_one]
    _ < _ := mul_lt_mul_of_pos_left hloglog (mul_pos (exp_pos _) hnpos)
