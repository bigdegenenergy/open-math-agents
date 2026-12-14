import OMAStatements.S_mo_507073

open OMA.S_mo_507073

theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  intro G _ H
  have hcore : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨inferInstance, H.normalCore_le, fun N hN hNH => by
      letI : N.Normal := hN
      exact Subgroup.normal_le_normalCore.mpr hNH⟩
  refine ⟨⟨H.normalCore, hcore, ?_⟩, hcore⟩
  intro L hL
  exact le_antisymm (hcore.2.2 L hL.1 hL.2.1)
    (hL.2.2 H.normalCore hcore.1 hcore.2.1)
