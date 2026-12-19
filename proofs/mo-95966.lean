import OMAStatements.S_mo_95966

namespace OMA.P_mo_95966

open CategoryTheory CategoryTheory.Limits

universe v u w w'

variable {C : Type u} [Category.{v} C] {A : Cᵒᵖ ⥤ Type v}

section Connected

variable {J : Type w} [Category.{w'} J] [IsConnected J]
variable (F : J ⥤ CostructuredArrow yoneda A)

private abbrev projection (A : Cᵒᵖ ⥤ Type v) := CostructuredArrow.proj yoneda A

private lemma coneLegsAgree (c : Cone (F ⋙ (projection A))) (i j : J) :
    yoneda.map (c.π.app i) ≫ (F.obj i).hom =
      yoneda.map (c.π.app j) ≫ (F.obj j).hom := by
  apply constant_of_preserves_morphisms
    (fun k => yoneda.map (c.π.app k) ≫ (F.obj k).hom) _ i j
  intro k l f
  have e : c.π.app k ≫ (F.map f).left = c.π.app l := c.w f
  erw [← e, Functor.map_comp, Category.assoc, CostructuredArrow.w]

private noncomputable def liftCone (c : Cone (F ⋙ (projection A))) : Cone F :=
  let j := Classical.arbitrary J
  { pt := CostructuredArrow.mk (yoneda.map (c.π.app j) ≫ (F.obj j).hom)
    π :=
      { app := fun i => CostructuredArrow.homMk (c.π.app i) (coneLegsAgree F c i j)
        naturality := fun _ _ f => CostructuredArrow.hom_ext _ _ (c.π.naturality f) } }

private lemma liftCone_map (c : Cone (F ⋙ (projection A))) :
    (projection A).mapCone (liftCone F c) = c := by
  cases c
  rfl

private noncomputable def liftConeIsLimit (c : Cone (F ⋙ (projection A))) (hc : IsLimit c) :
    IsLimit (liftCone F c) where
  lift s := CostructuredArrow.homMk (hc.lift ((projection A).mapCone s)) (by
    let j := Classical.arbitrary J
    change yoneda.map (hc.lift ((projection A).mapCone s)) ≫
      (yoneda.map (c.π.app j) ≫ (F.obj j).hom) = s.pt.hom
    erw [← Category.assoc, ← Functor.map_comp, hc.fac]
    exact CostructuredArrow.w (s.π.app j))
  fac s j := CostructuredArrow.hom_ext _ _ (hc.fac ((projection A).mapCone s) j)
  uniq s m hm := CostructuredArrow.hom_ext _ _ (hc.uniq ((projection A).mapCone s) m.left
    (fun j => congrArg CommaMorphism.left (hm j)))

private lemma connectedLimits [HasLimitsOfShape J C] :
    HasLimitsOfShape J (CostructuredArrow yoneda A) ∧ PreservesLimitsOfShape J (projection A) := by
  let c (F : J ⥤ CostructuredArrow yoneda A) := limit.cone (F ⋙ (projection A))
  refine ⟨⟨fun F => ⟨⟨liftCone F (c F), liftConeIsLimit F (c F) (limit.isLimit _)⟩⟩⟩, ⟨?_⟩⟩
  intro F
  apply preservesLimit_of_preserves_limit_cone (liftConeIsLimit F (c F) (limit.isLimit _))
  rw [liftCone_map]
  exact limit.isLimit _

end Connected

private def shape : Bool → Type
  | false => WalkingCospan
  | true => WalkingParallelPair

private instance shapeCategory (b : Bool) : SmallCategory (shape b) := by
  cases b
  · exact inferInstanceAs (SmallCategory WalkingCospan)
  · exact inferInstanceAs (SmallCategory WalkingParallelPair)

private lemma restrictedLimits {D : Type*} [Category D] {J : Type*} [Category J]
    (Q : ObjectProperty D) [HasLimitsOfShape J D] [Q.IsClosedUnderLimitsOfShape J] :
    HasLimitsOfShape J Q.FullSubcategory ∧ PreservesLimitsOfShape J Q.ι := by
  have h (F : J ⥤ Q.FullSubcategory) :
      ∃ c : Cone F, Nonempty (IsLimit c) ∧ Nonempty (IsLimit (Q.ι.mapCone c)) := by
    let c₀ := limit.cone (F ⋙ Q.ι)
    let c : Cone F :=
      { pt := ⟨c₀.pt, Q.prop_of_isLimit (limit.isLimit _) (fun j => (F.obj j).2)⟩
        π :=
          { app := fun j => ObjectProperty.homMk (c₀.π.app j)
            naturality := fun i j f => ObjectProperty.hom_ext _ (c₀.π.naturality f) } }
    have hc : IsLimit (Q.ι.mapCone c) := limit.isLimit _
    exact ⟨c, ⟨isLimitOfReflects Q.ι hc⟩, ⟨hc⟩⟩
  exact ⟨⟨fun F => by
    obtain ⟨c, ⟨hc⟩, _⟩ := h F
    exact ⟨⟨c, hc⟩⟩⟩, ⟨fun {F} => by
    obtain ⟨c, ⟨hc⟩, ⟨hmap⟩⟩ := h F
    exact preservesLimit_of_preserves_limit_cone hc hmap⟩⟩

private theorem restrictPresentation [HasFiniteLimits C] (P : IndObjectPresentation A) :
    ∃ R : IndObjectPresentation A, HasPullbacks R.I ∧ HasEqualizers R.I ∧
      PreservesLimitsOfShape WalkingCospan R.F ∧
      PreservesLimitsOfShape WalkingParallelPair R.F := by
  let D := CostructuredArrow yoneda A
  let T := P.toCostructuredArrow
  let Q := (ObjectProperty.ofObj T.obj).limitsClosure shape
  let T' : P.I ⥤ Q.FullSubcategory :=
    Q.lift T (fun i => ObjectProperty.le_limitsClosure _ _ _ (ObjectProperty.ofObj_apply T.obj i))
  have : (T' ⋙ Q.ι).Final := inferInstanceAs T.Final
  have : T'.Final := Functor.final_of_comp_full_faithful T' Q.ι
  have : Q.ι.Final := Functor.final_of_comp_full_faithful' T' Q.ι
  have : IsFiltered Q.FullSubcategory := IsFiltered.of_final T'
  have : LocallySmall.{v} D := CategoryTheory.locallySmall_self D
  obtain ⟨κ, hκ, hshape⟩ := HasCardinalLT.exists_regular_cardinal_forall.{v} shape
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : ObjectProperty.EssentiallySmall.{v} Q :=
    (ObjectProperty.ofObj T.obj).isEssentiallySmall_limitsClosure shape κ hshape
  let e := equivSmallModel.{v} Q.FullSubcategory
  let H := e.inverse ⋙ Q.ι
  have : H.Final := inferInstanceAs (e.inverse ⋙ Q.ι).Final
  have : IsFiltered (SmallModel.{v} Q.FullSubcategory) := IsFiltered.of_equivalence e
  let c := (Presheaf.tautologicalCocone A).whisker H
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm
    (Presheaf.isColimitTautologicalCocone A)
  let R : IndObjectPresentation A :=
    { I := SmallModel.{v} Q.FullSubcategory
      F := H ⋙ CostructuredArrow.proj yoneda A
      ι := c.ι
      isColimit := hc }
  have : HasLimitsOfShape WalkingCospan D := (connectedLimits (A := A)).1
  have : HasLimitsOfShape WalkingParallelPair D := (connectedLimits (A := A)).1
  have : PreservesLimitsOfShape WalkingCospan (CostructuredArrow.proj yoneda A) :=
    (connectedLimits (A := A)).2
  have : PreservesLimitsOfShape WalkingParallelPair (CostructuredArrow.proj yoneda A) :=
    (connectedLimits (A := A)).2
  have : Q.IsClosedUnderLimitsOfShape WalkingCospan :=
    (ObjectProperty.ofObj T.obj).instIsClosedUnderLimitsOfShapeLimitsClosure shape false
  have : Q.IsClosedUnderLimitsOfShape WalkingParallelPair :=
    (ObjectProperty.ofObj T.obj).instIsClosedUnderLimitsOfShapeLimitsClosure shape true
  have : HasLimitsOfShape WalkingCospan Q.FullSubcategory := (restrictedLimits Q).1
  have : HasLimitsOfShape WalkingParallelPair Q.FullSubcategory := (restrictedLimits Q).1
  have : PreservesLimitsOfShape WalkingCospan Q.ι := (restrictedLimits Q).2
  have : PreservesLimitsOfShape WalkingParallelPair Q.ι := (restrictedLimits Q).2
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · exact Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  · exact Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  · exact inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (H ⋙ CostructuredArrow.proj yoneda A))
  · exact inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair
      (H ⋙ CostructuredArrow.proj yoneda A))

end OMA.P_mo_95966

theorem OMA.solution : type_of% @OMA.S_mo_95966.main := by
  intro C _ _ A
  constructor
  · rintro ⟨⟨P⟩⟩
    exact OMA.P_mo_95966.restrictPresentation P
  · rintro ⟨P, _⟩
    exact CategoryTheory.Limits.IsIndObject.mk P
