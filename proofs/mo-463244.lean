import OMAStatements.S_mo_463244

open OMA.S_mo_463244

theorem OMA.solution : type_of% @OMA.S_mo_463244.main := by
  intro D mem he φ hA
  obtain ⟨e, he⟩ := he
  obtain ⟨A, hA, _⟩ := hA
  obtain ⟨y, _, hy⟩ := hA e (fun y h => absurd h (he y))
  exact he y hy
