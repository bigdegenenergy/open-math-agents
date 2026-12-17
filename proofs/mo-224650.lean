import OMAStatements.S_mo_224650

namespace OMA.P_mo_224650

private theorem discreteBanachManifold (X : Type*) :
    OMA.S_mo_224650.HasBanachManifoldTopology X := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := discreteTopology_bot X
  have complete : CompleteSpace PUnit :=
    completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  refine ⟨⊥, PUnit, inferInstance, ⟨inferInstance⟩, complete, inferInstance, ?_⟩
  exact ⟨ChartedSpace.ofDiscreteTopology⟩

end OMA.P_mo_224650

theorem OMA.solution : type_of% @OMA.S_mo_224650.main := by
  intro d k H _ I M _ _ _ _ _
  exact OMA.P_mo_224650.discreteBanachManifold _
