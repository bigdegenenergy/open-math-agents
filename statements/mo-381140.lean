import Mathlib

/-!
Source: https://mathoverflow.net/questions/381140

Let G be a finite group and V a finite-dimensional real representation. Take the
one-point compactification with its induced action fixing infinity. The reduced
integral singular chains of this based space, in the ordinary derived category
of integral G-representations, are the top reduced homology representation in
homological degree dim V. Its underlying integral module is isomorphic to ℤ.
This is the description in the question's comment using the action induced on
top reduced homology. The cohomological index for the same object is −dim V.
-/

namespace OMA.S_mo_381140

open CategoryTheory Limits
open scoped OnePoint

noncomputable section

variable {G V : Type} [Group G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

abbrev IntegralRep (G : Type) [Group G] := Action (ModuleCat.{0} ℤ) G

abbrev integralChains :
    TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))

instance derivedCategoryInstance (G : Type) [Group G] : HasDerivedCategory (IntegralRep G) :=
  HasDerivedCategory.standard _

def linearActionEquiv (ρ : Representation ℝ G V) (g : G) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (f := ρ g) (g := ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

def sphereAction (ρ : Representation ℝ G V) : Action TopCat.{0} G where
  V := TopCat.of (OnePoint V)
  ρ :=
    { toFun := fun g =>
        let e := (linearActionEquiv ρ g).toContinuousLinearEquiv.toHomeomorph.onePointCongr
        TopCat.ofHom ⟨e, e.continuous⟩
      map_one' := by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        cases x with
        | none => rfl
        | some x =>
          change (some (ρ 1 x) : Option V) = some x
          rw [map_one]
          rfl
      map_mul' := by
        intro g h
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        cases x with
        | none => rfl
        | some x =>
          change (some (ρ (g * h) x) : Option V) = some (ρ g (ρ h x))
          rw [map_mul]
          rfl }

def infinityIncl (ρ : Representation ℝ G V) :
    Action.trivial G (TopCat.of ({∞} : Set (OnePoint V))) ⟶ sphereAction ρ where
  hom := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  comm g := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    have hx : x.val = ∞ := x.property
    change x.val = OnePoint.map _ x.val
    rw [hx]
    rfl

def chainsAt (A : Action TopCat.{0} G) (n : ℕ) : IntegralRep G :=
  ((integralChains ⋙ HomologicalComplex.eval _ _ n).mapAction G).obj A

def chains (A : Action TopCat.{0} G) : ChainComplex (IntegralRep G) ℕ where
  X := chainsAt A
  d i j :=
    { hom := (integralChains.obj A.V).d i j
      comm := fun g => (integralChains.map (A.ρ g)).comm i j }
  shape i j hij := by
    apply Action.hom_ext
    exact (integralChains.obj A.V).shape i j hij
  d_comp_d' i j k _ _ := by
    apply Action.hom_ext
    exact (integralChains.obj A.V).d_comp_d i j k

def chainsMap {A B : Action TopCat.{0} G} (f : A ⟶ B) : chains A ⟶ chains B where
  f n := ((integralChains ⋙ HomologicalComplex.eval _ _ n).mapAction G).map f
  comm' i j _ := by
    apply Action.hom_ext
    exact (integralChains.map f.hom).comm i j

def reducedChains (ρ : Representation ℝ G V) : ChainComplex (IntegralRep G) ℕ :=
  cokernel (chainsMap (infinityIncl ρ))

def orientationRep (ρ : Representation ℝ G V) : IntegralRep G :=
  (reducedChains ρ).homology (Module.finrank ℝ V)

def derivedReducedChains (ρ : Representation ℝ G V) : DerivedCategory (IntegralRep G) :=
  DerivedCategory.Q.obj ((reducedChains ρ).extend ComplexShape.embeddingDownNat)

theorem main : ∀ (G V : Type) [Group G] [Finite G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V),
    Nonempty
      (derivedReducedChains ρ ≅
        (DerivedCategory.singleFunctor (IntegralRep G) (-(Module.finrank ℝ V : ℤ))).obj
          (orientationRep ρ)) ∧
    Nonempty ((orientationRep ρ).V ≅ ModuleCat.of ℤ ℤ) := by
  sorry

end

end OMA.S_mo_381140
