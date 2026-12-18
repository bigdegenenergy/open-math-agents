import OMAReductions.R_mo_95287_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_95287 (Ambient IsTetrahedron)

private theorem tetrahedron_has_interior {D : Set Ambient} (hD : IsTetrahedron D) :
    (interior D).Nonempty := by
  rcases hD with ⟨σ, rfl⟩
  rw [← σ.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  apply σ.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [finrank_euclideanSpace_fin, Fintype.card_fin]

 theorem OMA.solution : OMA.R_mo_95287_R1.H1 := by
  intro T hT hne htet hconv
  have hcompact : IsCompact (⋃₀ T) := hT.isCompact_sUnion (by
    intro D hD
    rcases htet D hD with ⟨σ, rfl⟩
    exact σ.isCompact_closedInterior)
  obtain ⟨D, hD⟩ := hne
  have hint : (interior (⋃₀ T)).Nonempty :=
    (tetrahedron_has_interior (htet D hD)).mono (interior_mono (Set.subset_sUnion_of_mem hD))
  obtain ⟨e, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hcompact.isBounded
  rw [hcompact.isClosed.closure_eq] at he
  exact ⟨(e.image (⋃₀ T)).trans (Homeomorph.setCongr he)⟩
