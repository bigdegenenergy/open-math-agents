import OMAStatements.S_mo_345869

open OMA.S_mo_345869

theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  intro f g hf hg x
  exact deriv_add hf.differentiableAt hg.differentiableAt
