import OMAStatements.S_mo_67469

-- Credit: @bigdegenenergy.
theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  intro G _ S
  exact ⟨Subgroup.centralizer_closure S,
    (Subgroup.centralizer_closure S).trans (Subgroup.centralizer_eq_iInf S)⟩
