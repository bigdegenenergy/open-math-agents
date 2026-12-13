import OMAStatements.S_mo_454862
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Conj
import Mathlib.LinearAlgebra.Span.Basic

open OMA.S_mo_454862
open CategoryTheory

namespace OMA.P_mo_454862

noncomputable def scalarCenter (R : Type) [CommRing R] : R ≃+* CatCenter (ModuleCat.{0} R) := by
  let s := Linear.toCatCenter R (ModuleCat.{0} R)
  apply RingEquiv.ofBijective s
  constructor
  · intro a b h
    have h₁ := congrArg (fun z : CatCenter (ModuleCat.{0} R) =>
      (z.app (ModuleCat.of R R)).hom (1 : R)) h
    change a * 1 = b * 1 at h₁
    simpa only [mul_one] using h₁
  · intro z
    refine ⟨(z.app (ModuleCat.of R R)).hom 1, CatCenter.ext _ _ (fun M => ?_)⟩
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    let f : ModuleCat.of R R ⟶ M :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
    have h := congrArg (fun g : ModuleCat.of R R ⟶ M => g.hom (1 : R)) (z.naturality f)
    change (z.app M).hom (f.hom 1) = f.hom ((z.app (ModuleCat.of R R)).hom 1) at h
    have hf (r : R) : f.hom r = r • x := rfl
    rw [hf, hf, one_smul] at h
    change (z.app (ModuleCat.of R R)).hom 1 • x = (z.app M).hom x
    exact h.symm

noncomputable def endMap {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] (X : C) : End X ≃+* End (F.obj X) where
  __ := (Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd X
  map_add' := fun x y => F.map_add

noncomputable def endConj {C : Type*} [Category C] [Preadditive C]
    {X Y : C} (i : X ≅ Y) : End X ≃+* End Y where
  __ := i.conj
  map_add' x y := by
    let f : X ⟶ X := x
    let g : X ⟶ X := y
    exact show i.inv ≫ (f + g) ≫ i.hom =
      ((i.inv ≫ f ≫ i.hom) + (i.inv ≫ g ≫ i.hom) : Y ⟶ Y) by
      rw [Preadditive.add_comp, Preadditive.comp_add]

noncomputable def centerEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.IsEquivalence] [F.Additive] :
    CatCenter C ≃+* CatCenter D := by
  let L := endMap ((Functor.whiskeringRight C C D).obj F) (𝟭 C)
  let U := endMap ((Functor.whiskeringLeft C D D).obj F) (𝟭 D)
  exact (L.trans (endConj (F.leftUnitor ≪≫ F.rightUnitor.symm))).trans U.symm

end OMA.P_mo_454862

theorem OMA.solution : type_of% @OMA.S_mo_454862.main := by
  intro R S _ _
  constructor
  · rintro ⟨e⟩
    letI : e.functor.Additive := e.functor.additive_of_preserves_binary_products
    exact ⟨(OMA.P_mo_454862.scalarCenter R).trans
      ((OMA.P_mo_454862.centerEquiv e.functor).trans (OMA.P_mo_454862.scalarCenter S).symm)⟩
  · rintro ⟨e⟩
    exact ⟨(ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm⟩
