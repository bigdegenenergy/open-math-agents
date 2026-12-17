import OMAStatements.S_mo_505932

open OMA.S_mo_505932

theorem OMA.solution : type_of% @OMA.S_mo_505932.main := by
  intro α X _ _ mu f g hf hg
  exact hf.add hg
