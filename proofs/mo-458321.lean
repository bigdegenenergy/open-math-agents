import OMAStatements.S_mo_458321

open OMA.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hlo hhi
  constructor
  · intro h
    exact ⟨by linarith, hhi, by ring⟩
  · intro h
    exact ⟨hlo, by linarith [lt_of_not_ge h], by ring⟩
