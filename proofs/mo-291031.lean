import OMAStatements.S_mo_291031

open OMA.S_mo_291031

theorem OMA.solution : type_of% @OMA.S_mo_291031.main := by
  intro A hA
  constructor
  · intro h M hM hAM
    exact IsSemisimpleRing.isSemisimpleModule
  · intro h
    exact h A
