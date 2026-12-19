import OMAStatements.S_mo_366730

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_366730

namespace OMA.P_mo_366730

noncomputable section

private abbrev P := ComplexPoint
private abbrev B : Scheme.{0} := P ⨿ P
private abbrev T : Scheme.{0} := P ⨿ B

private def foldPoint : B ⟶ P := coprod.desc (𝟙 P) (𝟙 P)

private def familyMap : T ⟶ B := coprod.map (𝟙 P) foldPoint

private lemma smooth_desc {U V W : Scheme.{0}} [IsAffine U] [IsAffine V] [IsAffine W]
    (f : U ⟶ W) (g : V ⟶ W) (hf : Smooth f) (hg : Smooth g) :
    Smooth (coprod.desc f g) := by
  let cover : Scheme.OpenCover.{0, 0} (U ⨿ V) := coprodOpenCover U V
  letI (j : cover.I₀) : IsAffine (cover.X j) := by
    rcases j with _ | _
    · exact inferInstanceAs (IsAffine U)
    · exact inferInstanceAs (IsAffine V)
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) cover ?_
  rintro (_ | _)
  · change ((coprod.inl ≫ coprod.desc f g).appTop).hom.Smooth
    rw [coprod.inl_desc]
    exact HasRingHomProperty.appTop (@Smooth.{0}) f hf
  · change ((coprod.inr ≫ coprod.desc f g).appTop).hom.Smooth
    rw [coprod.inr_desc]
    exact HasRingHomProperty.appTop (@Smooth.{0}) g hg

private lemma smooth_foldPoint : Smooth foldPoint :=
  smooth_desc _ _ inferInstance inferInstance

private lemma smooth_familyMap : Smooth familyMap := by
  have : Smooth foldPoint := smooth_foldPoint
  rw [familyMap, ← coprod.desc_comp_inl_comp_inr]
  apply smooth_desc <;> infer_instance

private lemma closed_inl : IsClosedImmersion (coprod.inl : P ⟶ B) :=
  IsClosedImmersion.of_isPreimmersion _ (by
    rw [← (isCompl_range_inl_inr P P).symm.compl_eq]
    exact (coprod.inr : P ⟶ B).isOpenEmbedding.isOpen_range.isClosed_compl)

private lemma finite_familyMap : IsFinite familyMap := by
  have : IsClosedImmersion (coprod.inl : P ⟶ B) := closed_inl
  have : IsClosedImmersion (coprod.inr : P ⟶ B) :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [← (isCompl_range_inl_inr P P).compl_eq]
      exact (coprod.inl : P ⟶ B).isOpenEmbedding.isOpen_range.isClosed_compl)
  have : IsFinite foldPoint := by unfold foldPoint; infer_instance
  rw [familyMap, ← coprod.desc_comp_inl_comp_inr]
  infer_instance

private lemma singularPoints_eq_empty {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] :
    singularPoints f = ∅ := by
  ext y
  have hy : Smooth (f.fiberToSpecResidueField y) := by
    exact smooth_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField y)) ‹Smooth f›
  simp [singularPoints, hy]

private lemma familyMap_not_injective : ¬ Function.Injective familyMap := by
  intro h
  let z : P := Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℂ)))
  have hu : (coprod.inr : B ⟶ T) ≫ familyMap = foldPoint ≫ (coprod.inr : P ⟶ B) :=
    coprod.inr_map (𝟙 P) foldPoint
  have hl : (coprod.inl : P ⟶ B) ≫ foldPoint = 𝟙 P := coprod.inl_desc _ _
  have hr : (coprod.inr : P ⟶ B) ≫ foldPoint = 𝟙 P := coprod.inr_desc _ _
  have ha : familyMap ((coprod.inr : B ⟶ T) ((coprod.inl : P ⟶ B) z)) =
      (coprod.inr : P ⟶ B) z := by
    rw [← Scheme.Hom.comp_apply (coprod.inr : B ⟶ T) familyMap, hu,
      Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (coprod.inl : P ⟶ B) foldPoint, hl]
    rfl
  have hb : familyMap ((coprod.inr : B ⟶ T) ((coprod.inr : P ⟶ B) z)) =
      (coprod.inr : P ⟶ B) z := by
    rw [← Scheme.Hom.comp_apply (coprod.inr : B ⟶ T) familyMap, hu,
      Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (coprod.inr : P ⟶ B) foldPoint, hr]
    rfl
  have hEq := (coprod.inr : B ⟶ T).isOpenEmbedding.injective (h (ha.trans hb.symm))
  exact inl_ne_inr P P z z hEq

end

end OMA.P_mo_366730

open OMA.P_mo_366730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366730.main) := by
  intro h
  let i : P ⟶ B := coprod.inl
  have : Smooth foldPoint := smooth_foldPoint
  have : Smooth familyMap := smooth_familyMap
  have : IsFinite familyMap := finite_familyMap
  have hi : IsClosedImmersion i := closed_inl
  have leftSquare : IsPullback i (𝟙 P) (𝟙 B) i :=
    IsPullback.of_id_snd
  have rightSquare : IsPullback (coprod.inl : P ⟶ T) (𝟙 P) familyMap i :=
    (isPullback_inl_inl_coprodMap (𝟙 P) foldPoint).flip
  obtain ⟨e⟩ := h B P B T foldPoint i (𝟙 P) (𝟙 B) familyMap
    hi (coprod.inl_desc (𝟙 P) (𝟙 P)) ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨(Over.isoMk leftSquare.isoPullback leftSquare.isoPullback_hom_snd).symm⟩
    ⟨(Over.isoMk rightSquare.isoPullback rightSquare.isoPullback_hom_snd).symm⟩
    (by rw [singularPoints_eq_empty]; exact ⟨isClosed_empty, Set.finite_empty⟩)
    (by rw [singularPoints_eq_empty, singularPoints_eq_empty])
    (by simp [singularPoints_eq_empty])
  let isoOverBase := (Over.forget B).mapIso e.symm
  have hmap : isoOverBase.hom = familyMap := by
    change e.inv.left = familyMap
    have hw := e.inv.w
    change e.inv.left ≫ 𝟙 B = familyMap at hw
    exact (Category.comp_id (e.inv.left : T ⟶ B)).symm.trans hw
  apply familyMap_not_injective
  rw [← hmap]
  exact isoOverBase.hom.isOpenEmbedding.injective
