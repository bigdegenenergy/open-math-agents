import OMAStatements.S_mse_4269988

open OMA.S_mse_4269988

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r hlo hhi
    rcases le_total (2 ^ r : ℤ) t with h | h
    · rw [min_eq_left h] at hlo
      rw [max_eq_right h] at hhi
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      omega
    · rw [min_eq_right h] at hlo
      rw [max_eq_left h] at hhi
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      omega
  · exact ⟨5, 1, 7, 2, 11, by decide⟩
