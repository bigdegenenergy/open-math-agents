import OMAStatements.S_mo_218146

open OMA.S_mo_218146

theorem OMA.solution : type_of% @OMA.S_mo_218146.main := by
  intro C _ _
  exact ⟨CategoryTheory.Mon.equivLaxMonoidalFunctorPUnit (C := C)⟩
