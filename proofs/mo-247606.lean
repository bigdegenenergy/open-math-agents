import OMAStatements.S_mo_247606

open OMA.S_mo_247606
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_247606.main := by
  refine ⟨⟨nerveAdjunction⟩, ⟨nerveFunctor.fullyfaithful⟩,
    nerveAdjunction.rightAdjoint_preservesLimits, ?_⟩
  intro C D _ _ L R h
  obtain ⟨adj⟩ := h
  exact adj.rightAdjoint_preservesLimits
