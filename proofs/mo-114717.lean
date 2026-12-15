import OMAStatements.S_mo_114717

open OMA.S_mo_114717

theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  intro E F _ _ _ _ _ h hh
  have hcompl := h.ker.isCompl_orthogonal
  let f := h.domRestrict h.kerᗮ
  have hbij : Function.Bijective f :=
    ⟨LinearMap.injective_domRestrict_iff.mpr hcompl.disjoint.symm,
      (LinearMap.surjective_domRestrict_iff hh).mpr hcompl.codisjoint.symm⟩
  let e := LinearEquiv.ofBijective f hbij
  refine ⟨hcompl, hbij, h.kerᗮ.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · ext y
    change f (e.symm y) = y
    exact LinearEquiv.apply_ofBijective_symm_apply f y
  · rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr e.symm.surjective), Submodule.range_subtype]
