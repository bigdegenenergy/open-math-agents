import OMAStatements.S_mse_4655227

open OMA.S_mse_4655227 Real

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hp := Real.pi_pos
  have hlo : π / 3 < arccos (1 / 3) := by
    calc
      π / 3 = arccos (1 / 2) := by
        rw [← cos_pi_div_three, arccos_cos (by linarith) (by linarith)]
      _ < arccos (1 / 3) := arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hcos : cos (2 * π / 5) < 1 / 3 := by
    have hs : √(5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
    have hnonneg := sqrt_nonneg (5 : ℝ)
    have hroot : √(5 : ℝ) < 7 / 3 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hnonneg : 0 ≤ √(5 : ℝ))]
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
    nlinarith
  have hhi : arccos (1 / 3) < 2 * π / 5 := by
    calc
      arccos (1 / 3) < arccos (cos (2 * π / 5)) :=
        arccos_lt_arccos (neg_one_le_cos _) hcos (by norm_num)
      _ = 2 * π / 5 := arccos_cos (by linarith) (by linarith)
  refine ⟨hlo, hhi, ?_⟩
  intro n heq
  have hangle : 0 < arccos (1 / 3) := by linarith
  by_cases hn : n ≤ 5
  · have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hn' hangle.le
    linarith
  · have hn' : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    have hmul := mul_le_mul_of_nonneg_right hn' hangle.le
    linarith
