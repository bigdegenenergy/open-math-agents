import OMAReductions.R_mo_501537_R1

-- Credit @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_501537_R1.H1 := by
  intro G H _ _ _ _ f hf hcard
  have hmap : Function.Surjective (Subgroup.map f) :=
    ((Nat.bijective_iff_injective_and_card (Subgroup.map f)).2
      ⟨Subgroup.map_injective hf, hcard⟩).2
  obtain ⟨K, hK⟩ := hmap (⊤ : Subgroup H)
  intro y
  have hy : y ∈ K.map f := hK.symm ▸ Subgroup.mem_top y
  obtain ⟨x, _, hx⟩ := Subgroup.mem_map.mp hy
  exact ⟨x, hx⟩
