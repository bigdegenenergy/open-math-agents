import OMAStatements.S_mo_438613

open OMA.S_mo_438613

theorem OMA.solution : type_of% @OMA.S_mo_438613.main := by
  intro a b c
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_assoc]
