import OMAStatements.S_mo_370589

open OMA.S_mo_370589

theorem OMA.solution : type_of% @OMA.S_mo_370589.main := by
  intro n
  exact ⟨Polynomial.cyclotomic.monic n ℤ, Polynomial.natDegree_cyclotomic n ℤ⟩
