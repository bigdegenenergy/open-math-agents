import OMAStatements.S_mse_3385196

open OMA.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  have hs : (0 : ℚ) < S := by exact_mod_cast hS
  have hd : 0 < 1 + 2 * (S : ℚ) := by positivity
  have hsim : similarity 1 (2 * S) = (1 + 2 * (S : ℚ)) / (2 * (2 * (S : ℚ))) := by
    simp [similarity, Nat.cast_mul]
  rw [hsim, div_div_eq_mul_div] at h
  have he := (div_eq_iff hd.ne').mp h
  have hlo : (k : ℚ) < 2 * (S : ℚ) := by
    refine lt_of_mul_lt_mul_right ?_ hd.le
    nlinarith only [he, hs]
  have hhi : 2 * (S : ℚ) < (k : ℚ) + 1 := by
    refine lt_of_mul_lt_mul_right ?_ hd.le
    nlinarith only [he]
  have hlo' : k < 2 * S := by exact_mod_cast hlo
  have hhi' : 2 * S < k + 1 := by exact_mod_cast hhi
  omega
