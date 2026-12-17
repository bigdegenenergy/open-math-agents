import OMAStatements.S_mo_420201

open OMA.S_mo_420201

theorem OMA.solution : type_of% @OMA.S_mo_420201.main := by
  intro X Y Z _ _ _ f g kf kg hf hg
  exact ⟨hg.comp hf, hf.dist_le_mul⟩
