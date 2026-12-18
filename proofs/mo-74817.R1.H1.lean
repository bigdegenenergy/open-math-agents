import OMAReductions.R_mo_74817_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_74817

theorem OMA.solution : OMA.R_mo_74817_R1.H1 := by
  classical
  unfold OMA.R_mo_74817_R1.H1
  intro n _ _ P hcover
  obtain ⟨m, U, p, hU, hpieces⟩ := hcover
  have piece_subset (i : Fin (m + 1)) : U i ⊆ P.inside := by
    rw [hU]
    exact Set.subset_iUnion U i
  refine ⟨p, piece_subset 0 (hpieces 0).2.2, ?_⟩
  intro z hz
  by_cases hzp : z = p
  · exact Or.inl hzp
  right
  intro c
  rw [hU, closure_iUnion_of_finite] at hz
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨ho, hc, hp⟩ := hpieces i
  have hpi : p ∈ interior (U i) := by
    rwa [ho.interior_eq]
  change Leg P.inside p z ∧ z = z
  exact ⟨⟨Ne.symm hzp, (hc.openSegment_interior_closure_subset_interior hpi hzi).trans
    (interior_subset.trans (piece_subset i))⟩, rfl⟩
