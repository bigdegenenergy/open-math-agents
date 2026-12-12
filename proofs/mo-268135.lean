import OMAStatements.S_mo_268135

open CategoryTheory TopologicalSpace TopCat TopCat.Presheaf AlgebraicGeometry Topology
open OMA.S_mo_268135

namespace OMA.P_mo_268135

theorem pushforwardStalkNaturality {A B : TopCat} (f : A ⟶ B)
    {P Q : A.Presheaf CommRingCat} (η : P ⟶ Q) (x : A) :
    (stalkFunctor CommRingCat (f x)).map ((pushforward CommRingCat f).map η) ≫
        Q.stalkPushforward CommRingCat f x =
      P.stalkPushforward CommRingCat f x ≫ (stalkFunctor CommRingCat x).map η := by
  apply stalk_hom_ext ((pushforward CommRingCat f).obj P)
  intro U hx
  erw [stalkFunctor_map_germ_assoc, stalkPushforward_germ, stalkPushforward_germ_assoc,
    stalkFunctor_map_germ] <;> rfl

theorem inclusionStalkIso (X : Scheme) (S : Set X) (x : TopCat.of S) :
    IsIso ((inclusionData X S).stalkMap x) := by
  let f := subsetToHull X S
  let F := (hull X S).presheaf
  let P := subspacePresheaf X S
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of S)) P
  have he : (inclusionData X S).stalkMap x =
      (stalkPullbackIso CommRingCat f F x).hom ≫ (stalkFunctor CommRingCat x).map η := by
    change (stalkFunctor CommRingCat (f x)).map
        (((pullbackPushforwardAdjunction CommRingCat f).unit.app F) ≫
          (pushforward CommRingCat f).map η) ≫
        (subspaceRinged X S).presheaf.stalkPushforward CommRingCat f x =
      (stalkPullbackHom CommRingCat f F x) ≫ (stalkFunctor CommRingCat x).map η
    unfold stalkPullbackHom
    rw [Functor.map_comp]
    erw [Category.assoc, pushforwardStalkNaturality f η x, ← Category.assoc]
  rw [he]
  exact IsIso.comp_isIso' (stalkPullbackIso CommRingCat f F x).isIso_hom
    (stalkFunctor_map_unit_toSheafify_isIso x CommRingCat P)

theorem localize (X : Scheme) (S : Set X) : Locality X S := by
  constructor
  · intro x
    letI := inclusionStalkIso X S x
    letI := (hull X S).toLocallyRingedSpace.isLocalRing (subsetToHull X S x)
    exact (asIso ((inclusionData X S).stalkMap x)).commRingCatIsoToRingEquiv.isLocalRing
  · intro x
    letI := inclusionStalkIso X S x
    exact isLocalHom_of_isIso _

theorem closedInclusionIso (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (localize X S).inclusion := by
  let f := (localize X S).inclusion
  have hs : S = ((hullIdeal X S).support : Set X) := by
    rw [hullIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hS.closure_eq.symm
  let e : S ≃ₜ ((hullIdeal X S).support : Set X) := Homeomorph.setCongr hs
  have he : (f.base : S → ((hullIdeal X S).support : Set X)) = e := by
    funext x
    apply Subtype.ext
    rfl
  have hf : IsHomeomorph f.base := he ▸ e.isHomeomorph
  letI (x : (localize X S).space) : IsIso (f.stalkMap x) := inclusionStalkIso X S x
  letI := LocallyRingedSpace.IsOpenImmersion.of_stalk_iso f hf.isOpenEmbedding
  letI : Epi f.base := (TopCat.epi_iff_surjective _).mpr hf.surjective
  exact LocallyRingedSpace.IsOpenImmersion.to_iso f

end OMA.P_mo_268135

open OMA.P_mo_268135

theorem OMA.solution : type_of% @OMA.S_mo_268135.main := by
  refine ⟨localize, closedInclusionIso, ?_⟩
  intro B X Y p q S T hS hT
  let F := Over.post (X := B) Scheme.forgetToLocallyRingedSpace
  let iS := @asIso _ _ _ _ (localize X S).inclusion (closedInclusionIso X S hS)
  let iT := @asIso _ _ _ _ (localize Y T).inclusion (closedInclusionIso Y T hT)
  let eS : (localize X S).over p ≅ F.obj (hullOver p S) :=
    Over.isoMk iS rfl
  let eT : (localize Y T).over q ≅ F.obj (hullOver q T) :=
    Over.isoMk iT rfl
  exact ⟨(Iso.homCongr eS eT).trans (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm⟩
