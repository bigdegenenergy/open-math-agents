import OMAStatements.S_mse_1463216

open OMA.S_mse_1463216

theorem OMA.solution : type_of% @OMA.S_mse_1463216.main := by
  intro D r b
  cases r <;> cases b
  all_goals rw [value]
  · simp
  all_goals simpa only [Nat.cast_zero, Nat.cast_succ] using le_max_left _ _
