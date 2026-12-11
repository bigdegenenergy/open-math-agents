import OMAStatements.S_arxiv_2312_03981

open OMA.S_arxiv_2312_03981

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_03981.main := by
  intro G _ H hH
  constructor
  · intro hG
    infer_instance
  · intro hRF
    rw [Group.residuallyFinite_iff_exists_finiteIndex]
    intro g hg
    by_cases hmem : g ∈ H
    · let x : H := ⟨g, hmem⟩
      have hx : x ≠ 1 := fun heq => hg (congrArg Subtype.val heq)
      obtain ⟨K, hK, hxK⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp hRF x hx
      refine ⟨K.map H.subtype, Subgroup.finiteIndex_iff.mpr ?_, ?_⟩
      · rw [Subgroup.index_map_subtype]
        exact mul_ne_zero hK.index_ne_zero hH.index_ne_zero
      · change H.subtype x ∉ K.map H.subtype
        exact fun h => hxK ((Subgroup.mem_map_iff_mem H.subtype_injective).mp h)
    · exact ⟨H, hH, hmem⟩
