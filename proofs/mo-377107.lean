import OMAStatements.S_mo_377107

open OMA.S_mo_377107

theorem OMA.solution : type_of% @OMA.S_mo_377107.main := by
  intro n _ K _ _ _
  exact ⟨⟨IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))⟩,
    IsCyclotomicExtension.isAbelianGalois {n} ℚ K⟩
