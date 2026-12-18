import OMAStatements.S_mse_4263930

open OMA.S_mse_4263930

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r _ hm
  have hA : 0 < (2 : ℤ) ^ r := by positivity
  rcases le_total ((2 : ℤ) ^ r) t with h | h
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    have h1 : 0 ≤ m + 2 ^ r := by linarith
    have h2 : m - t + 1 ≤ 0 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
  · rw [min_eq_right h, max_eq_left h] at hm
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    have h1 : 0 ≤ m + t := by linarith
    have h2 : m - 2 ^ r + 1 ≤ 0 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
