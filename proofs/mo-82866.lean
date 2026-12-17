import OMAStatements.S_mo_82866

open OMA.S_mo_82866

theorem OMA.solution : type_of% @OMA.S_mo_82866.main := by
  refine ⟨⟨fun b => (-(b (0,1))) • dx + (b (1,0)) • dy, ?_⟩, ?_⟩
  · intro a b
    simp [wedge, pairing, dx, dy]
  · intro s hs h
    have := hs dy dy
    rw [h] at this
    norm_num [wedge, pairing, dx, dy] at this
