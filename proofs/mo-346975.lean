import OMAStatements.S_mo_346975

open OMA.S_mo_346975

open CategoryTheory

namespace OMA.P_mo_346975

instance botSub : (⊥ : GrothendieckTopology TopCat.{0}).Subcanonical :=
  GrothendieckTopology.Subcanonical.of_le (K := Sheaf.canonicalTopology TopCat.{0}) bot_le

end OMA.P_mo_346975

theorem OMA.solution : type_of% @OMA.S_mo_346975.main := by
  refine ⟨⊥, OMA.P_mo_346975.botSub, ?_⟩
  intro A B R p q _ hp x
  have h1 : Epi ((sheafBotEquivalence (C := TopCat.{0}) (Type 1)).functor.map p) :=
    inferInstance
  rw [NatTrans.epi_iff_epi_app] at h1
  have h2 := h1 (Opposite.op A)
  rw [epi_iff_surjective] at h2
  obtain ⟨r0, hr⟩ := h2 ⟨𝟙 A⟩
  let r : R.obj.obj (Opposite.op A) := r0
  have hr' : p.hom.app (Opposite.op A) r = ⟨𝟙 A⟩ := hr
  refine ⟨A, 𝟙 A, (q.hom.app (Opposite.op A) r).down,
    (⊥ : GrothendieckTopology TopCat.{0}).uliftYonedaEquiv.symm r, ?_, ⟨x, rfl⟩, ?_, ?_⟩
  · exact Topology.IsOpenEmbedding.id
  · apply (⊥ : GrothendieckTopology TopCat.{0}).uliftYonedaEquiv.injective
    rw [GrothendieckTopology.uliftYonedaEquiv_comp, Equiv.apply_symm_apply,
      GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map]
    exact hr'
  · apply (⊥ : GrothendieckTopology TopCat.{0}).uliftYonedaEquiv.injective
    rw [GrothendieckTopology.uliftYonedaEquiv_comp, Equiv.apply_symm_apply,
      GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map]
    rfl
