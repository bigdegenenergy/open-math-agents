import OMAStatements.S_mo_431146

open OMA.S_mo_431146

theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  intro X _ _
  exact CompactT2.Projective.extremallyDisconnected (StoneCech.projective (X := X))
