import OMAStatements.S_mo_381910

open OMA.S_mo_381910

theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  intros α E _ _ f g
  exact norm_add_le f g
