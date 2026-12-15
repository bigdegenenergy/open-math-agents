import OMAStatements.S_mo_461730

open OMA.S_mo_461730

theorem OMA.solution : type_of% @OMA.S_mo_461730.main := by
  intro X hX
  exact ⟨{ X with h11 := X.h12, h12 := X.h11, h11_pos := hX }, rfl, rfl⟩
