import OMAStatements.S_mo_261706
import Mathlib.CategoryTheory.Adjunction.Limits

open OMA.S_mo_261706
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_261706

universe u v

variable {U R S I : Type u} [CommRing R] [CommRing S] {α : CechCocycle2 U R}

theorem homEq {M N : CocycleTwistedMod U R α} {f g : M ⟶ N}
    (h : ∀ x, f.app x = g.app x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem evalReflects : (untwistEval U R α).ReflectsIsomorphisms := by
  constructor
  intro M N f hf
  haveI h (x : U) : IsIso (f.app x) := (isIso_pi_iff ((untwistEval U R α).map f)).mp hf x
  let g : N ⟶ M := {
    app := fun x => inv (f.app x)
    comm := fun x y => by
      apply (cancel_epi (f.app x)).mp
      rw [IsIso.hom_inv_id_assoc, ← Category.assoc, f.comm, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id] }
  refine ⟨g, homEq (fun x => ?_), homEq (fun x => ?_)⟩
  · exact IsIso.hom_inv_id (f.app x)
  · exact IsIso.inv_hom_id (f.app x)

noncomputable def sumObj (F : I → CocycleTwistedMod U R α) : CocycleTwistedMod U R α where
  fiber x := ∐ fun i => (F i).fiber x
  trans x y := Sigma.mapIso (fun i => (F i).trans x y)
  trans_refl x := by
    apply Iso.ext
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_mapIso_hom, (F i).trans_refl x]
    simp
  trans_cocycle x y z := by
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_mapIso_hom_assoc, Category.assoc, Sigma.ι_mapIso_hom, Linear.comp_smul]
    rw [← Category.assoc, (F i).trans_cocycle, Linear.smul_comp]

noncomputable def sumInj (F : I → CocycleTwistedMod U R α) (i : I) : F i ⟶ sumObj F where
  app x := Sigma.ι (fun j => (F j).fiber x) i
  comm x y := Sigma.ι_mapIso_hom (fun j => (F j).trans x y) i

noncomputable def sumCofan (F : I → CocycleTwistedMod U R α) : Cofan F :=
  Cofan.mk (sumObj F) (sumInj F)

noncomputable def sumIsColimit (F : I → CocycleTwistedMod U R α) : IsColimit (sumCofan F) := by
  refine Cofan.IsColimit.mk _ (fun t => ⟨fun x => Sigma.desc (fun i => (t.inj i).app x), ?_⟩)
    (fun t i => homEq (fun x => Sigma.ι_desc _ i)) ?_
  · intro x y
    apply Sigma.hom_ext
    intro i
    change Sigma.ι _ i ≫ (Sigma.desc (fun j => (t.inj j).app x) ≫ (t.pt.trans x y).hom) =
      Sigma.ι _ i ≫ ((Sigma.mapIso (fun j => (F j).trans x y)).hom ≫
        Sigma.desc (fun j => (t.inj j).app y))
    simpa only [Sigma.ι_desc_assoc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_desc] using (t.inj i).comm x y
  · intro t m h
    apply homEq
    intro x
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    exact congrArg (fun f : F i ⟶ t.pt => f.app x) (h i)

noncomputable def piSumIsColimit {C : Type v} [Category.{u} C] {F : I → U → C}
    {P : U → C} (ι : ∀ i, F i ⟶ P)
    (h : ∀ x, IsColimit (Cofan.mk (P x) (fun i => ι i x))) :
    IsColimit (Cofan.mk P ι) := by
  refine Cofan.IsColimit.mk _ (fun t x => Cofan.IsColimit.desc (h x) (fun i => t.inj i x))
    (fun t i => funext (fun x => Cofan.IsColimit.fac (h x) _ i)) ?_
  intro t m hm
  apply funext
  intro x
  apply Cofan.IsColimit.hom_ext (h x)
  intro i
  rw [Cofan.IsColimit.fac]
  exact congr_fun (hm i) x

theorem evalPreserves : PreservesColimitsOfShape (Discrete I) (untwistEval U R α) := by
  letI (F : I → CocycleTwistedMod U R α) : PreservesColimit (Discrete.functor F) (untwistEval U R α) :=
    preservesColimit_of_preserves_colimit_cocone (sumIsColimit F)
      ((Cofan.isColimitMapCoconeEquiv (untwistEval U R α) F (sumCofan F)).symm
        (piSumIsColimit _ (fun x => coproductIsCoproduct (fun i => (F i).fiber x))))
  exact preservesColimitsOfShape_of_discrete _

theorem coverPreserves (ρ : R →+* S) :
    PreservesColimitsOfShape (Discrete I) (untwistedCoverPushforward U ρ) := by
  letI (F : I → U → ModuleCat S) :
      PreservesColimit (Discrete.functor F) (untwistedCoverPushforward U ρ) := by
    let P (x : U) := ∐ fun i => F i x
    let ι (i : I) : F i ⟶ P := fun x => Sigma.ι (fun j => F j x) i
    apply preservesColimit_of_preserves_colimit_cocone (piSumIsColimit ι (fun x => coproductIsCoproduct _))
    refine (Cofan.isColimitMapCoconeEquiv (untwistedCoverPushforward U ρ) F (Cofan.mk P ι)).symm ?_
    exact piSumIsColimit _ (fun x =>
      isColimitOfHasCoproductOfPreservesColimit (ModuleCat.restrictScalars ρ) (fun i => F i x))
  exact preservesColimitsOfShape_of_discrete _

end OMA.P_mo_261706

open OMA.P_mo_261706

theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro DXα DYβ DXU DU _ _ _ _ I _ _ Rf RfU uY uX _ _ _ _ h
    letI := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := Discrete I) (G := uY)
    letI := preservesColimitsOfShape_of_natIso (J := Discrete I) h.some.symm
    letI := preservesColimitsOfShape_of_reflects_of_preserves (J := Discrete I) Rf uY
    exact ⟨inferInstance, inferInstance, fun F => inferInstanceAs (IsIso (sigmaComparison Rf F))⟩
  · intro R S A B _ _ _ _ φ ηR ηS ψ I h
    refine ⟨inferInstance, inferInstance, ⟨?_⟩, inferInstance⟩
    exact (ModuleCat.restrictScalarsComp ηR ψ).symm ≪≫
      ModuleCat.restrictScalarsComp' φ ηS _ h
  · intro U R S _ _ ρ α I
    letI : HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) :=
      hasCoproducts_of_colimit_cofans sumCofan sumIsColimit I
    letI := evalReflects (α := α)
    letI := evalPreserves (I := I) (α := α)
    letI := evalPreserves (I := I) (α := α.map ρ)
    letI := coverPreserves (I := I) (U := U) ρ
    have e : twistedPushforward ρ α ⋙ untwistEval U R α ≅
        untwistEval U S (α.map ρ) ⋙ untwistedCoverPushforward U ρ :=
      Iso.refl _
    letI := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := Discrete I) (G := untwistEval U R α)
    letI := preservesColimitsOfShape_of_natIso (J := Discrete I) e.symm
    exact ⟨inferInstance, ⟨inferInstance⟩, inferInstance, ⟨e⟩,
      preservesColimitsOfShape_of_reflects_of_preserves _ (untwistEval U R α)⟩
