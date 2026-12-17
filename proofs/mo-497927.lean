import OMAStatements.S_mo_497927

open OMA.S_mo_497927

theorem OMA.solution : type_of% @OMA.S_mo_497927.main := by
  intro x hx
  exact Chebyshev.psi_le hx
