import OMAStatements.S_mo_198471

open OMA.S_mo_198471

theorem OMA.solution : type_of% @OMA.S_mo_198471.main := by
  intro x ε₁ ε₂ h t ht
  exact le_trans h ht
