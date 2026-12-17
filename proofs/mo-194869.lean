import OMAStatements.S_mo_194869

open OMA.S_mo_194869

theorem OMA.solution : type_of% @OMA.S_mo_194869.main := by
  intro f x x₀ n hx hf hdiff
  exact taylor_mean_remainder_lagrange hx hf hdiff
