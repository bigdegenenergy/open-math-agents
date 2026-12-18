import OMAStatements.S_mo_306777

namespace OMA.P_mo_306777

open AlgebraicGeometry CategoryTheory Limits
open OMA.S_mo_306777

universe u

noncomputable section

def smoothBase (S : Scheme.{u}) : SmoothOver S :=
  ⟨base S, (inferInstance : Smooth (𝟙 S))⟩

lemma section_projection {S : Scheme.{u}} (X : Over S) (n : ℕ) :
    sectionAt X n ≫ projection X = 𝟙 X := by
  ext : 1
  exact AffineSpace.homOfVector_over _ _

lemma mapped_section_projection {S : Scheme.{u}} (X : Over S) (n : ℕ) :
    (restrictedYoneda S).map (sectionAt X n) ≫
      (restrictedYoneda S).map (projection X) = 𝟙 _ := by
  rw [← Functor.map_comp, section_projection]
  exact (restrictedYoneda S).map_id X

lemma into_base_unique {S : Scheme.{u}} {F : Presheaf S}
    (f g : F ⟶ (restrictedYoneda S).obj (base S)) : f = g := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  exact Over.mkIdTerminal.hom_ext _ _

lemma endpoint_ne {S : Scheme.{u}} (hS : Nonempty S) : endpoint S 0 ≠ endpoint S 1 := by
  intro h
  have atBase := NatTrans.congr_app h (Opposite.op (smoothBase S))
  have atId := congrArg (fun f => f (𝟙 (base S))) atBase
  change 𝟙 (base S) ≫ sectionAt (base S) 0 =
    𝟙 (base S) ≫ sectionAt (base S) 1 at atId
  simp only [Category.id_comp] at atId
  have atCoord := congrArg
    (fun f : base S ⟶ affineLine (base S) =>
      f.left.appTop (AffineSpace.coord S PUnit.unit)) atId
  change
    (AffineSpace.homOfVector (𝟙 S) (fun _ : PUnit.{u + 1} => ((0 : ℕ) : Γ(S, ⊤)))).appTop
        (AffineSpace.coord S PUnit.unit) =
      (AffineSpace.homOfVector (𝟙 S) (fun _ : PUnit.{u + 1} => ((1 : ℕ) : Γ(S, ⊤)))).appTop
        (AffineSpace.coord S PUnit.unit) at atCoord
  have h01 : (0 : Γ(S, ⊤)) = 1 := by
    simpa only [AffineSpace.homOfVector_appTop_coord, Nat.cast_zero, Nat.cast_one] using atCoord
  let : Nonempty (⊤ : S.Opens) := by
    obtain ⟨x⟩ := hS
    exact ⟨⟨x, by simp⟩⟩
  exact zero_ne_one h01

lemma endpoint_localEquivalence (S : Scheme.{u}) :
    (affineLineLocal S).isLocal (endpoint S 0) := by
  intro F hF
  let X := base S
  let p := (restrictedYoneda S).map (projection X)
  let s := endpoint S 0
  have hp : Function.Bijective (fun g : (restrictedYoneda S).obj X ⟶ F => p ≫ g) :=
    hF (smoothBase S)
  have hs : s ≫ p = 𝟙 _ := mapped_section_projection X 0
  have hcomp (g : (restrictedYoneda S).obj X ⟶ F) : s ≫ (p ≫ g) = g := by
    rw [← Category.assoc, hs, Category.id_comp]
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := hp.surjective a
    obtain ⟨b', rfl⟩ := hp.surjective b
    change s ≫ (p ≫ a') = s ≫ (p ≫ b') at hab
    rw [hcomp, hcomp] at hab
    rw [hab]
  · intro g
    exact ⟨p ≫ g, hcomp g⟩

lemma pullback_local (S : Scheme.{u}) :
    affineLineLocal S (pullback (endpoint S 0) (endpoint S 1)) := by
  have unique {F : Presheaf S}
      (f g : F ⟶ pullback (endpoint S 0) (endpoint S 1)) : f = g :=
    pullback.hom_ext (into_base_unique _ _) (into_base_unique _ _)
  intro X
  constructor
  · intro f g _
    exact unique f g
  · intro g
    let X' := (smoothProperty S).ι.obj X
    refine ⟨(restrictedYoneda S).map (sectionAt X' 0) ≫ g, ?_⟩
    exact unique _ _

lemma pullback_projection_not_localEquivalence {S : Scheme.{u}} (hS : Nonempty S) :
    ¬ (affineLineLocal S).isLocal (pullback.snd (endpoint S 0) (endpoint S 1)) := by
  intro h
  let E := pullback (endpoint S 0) (endpoint S 1)
  obtain ⟨g, _⟩ := (h E (pullback_local S)).surjective (𝟙 E)
  have hf : g ≫ pullback.fst (endpoint S 0) (endpoint S 1) = 𝟙 _ :=
    into_base_unique _ _
  have hg : g ≫ pullback.snd (endpoint S 0) (endpoint S 1) = 𝟙 _ :=
    into_base_unique _ _
  have hsections :
      g ≫ (pullback.fst (endpoint S 0) (endpoint S 1) ≫ endpoint S 0) =
        g ≫ (pullback.snd (endpoint S 0) (endpoint S 1) ≫ endpoint S 1) := by
    rw [pullback.condition]
  rw [← Category.assoc, ← Category.assoc, hf, hg, Category.id_comp, Category.id_comp]
    at hsections
  exact endpoint_ne hS hsections

end

end OMA.P_mo_306777

theorem OMA.solution : type_of% @OMA.S_mo_306777.main := by
  intro S hS
  exact ⟨OMA.P_mo_306777.endpoint_localEquivalence S,
    OMA.P_mo_306777.pullback_projection_not_localEquivalence hS⟩
