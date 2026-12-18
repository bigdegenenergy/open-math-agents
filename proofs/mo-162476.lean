import OMAStatements.S_mo_162476

open OMA.S_mo_162476

theorem OMA.solution : type_of% @OMA.S_mo_162476.main := by
  constructor
  · intro x y
    revert x y
    decide
  · decide
