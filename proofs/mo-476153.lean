import OMAStatements.S_mo_476153

open OMA.S_mo_476153

theorem OMA.solution : type_of% @OMA.S_mo_476153.main := by
  intro E _ _
  refine ⟨isCompactOperator_zero, ?_, ?_⟩
  · intro f g hf hg
    exact hf.add hg
  · intro f u hf
    exact ⟨hf.comp_clm u, hf.clm_comp u⟩
