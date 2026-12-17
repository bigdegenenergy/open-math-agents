import Mathlib

/-!
# Derived category and resolution of singularities

Source: https://mathoverflow.net/questions/445447

Can an isolated Gorenstein singularity `(X, x)` of dimension at least two have a
resolution `f : Y → X` with distinct exceptional divisor components `E₁, E₂` and
smooth curves `C, D ⊆ Y` that meet their respective components at exactly one point
and avoid every other component, such that `f_*𝒪_C` and `f_*𝒪_D` are isomorphic
objects of `Dᵇ(X)`?

We use the algebraic interpretation: the curves are closed smooth subvarieties
of pure dimension one. We use exceptional divisor for the full exceptional
locus when it is of pure codimension one, as in
https://mathoverflow.net/a/93219. Here it lies over the isolated singular point. A pushforward in the question is the ordinary
pushforward, placed in degree zero. We use the bounded derived category of
sheaves of modules on `X`. For these degree-zero objects the isomorphism question
is the same in the coherent interpretation, by full faithfulness of the
degree-zero embeddings.
-/

namespace OMA.S_mo_445447

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open scoped AlgebraicGeometry

universe u

/-- The exceptional fiber as a subspace of the resolution. -/
def fiberSet {X Y : Scheme.{u}} (f : Y ⟶ X) (x : X) : Set Y :=
  f ⁻¹' {x}

/-- A component of the exceptional fiber, viewed as a subset of the resolution. -/
def FiberComponent {X Y : Scheme.{u}} (f : Y ⟶ X) (x : X) (E : Set Y) : Prop :=
  ∃ Z ∈ irreducibleComponents (fiberSet f x),
    Subtype.val '' Z = E

/-- A Noetherian local ring is Gorenstein if its self-injective dimension is finite. -/
def gorensteinAt (X : Scheme.{u}) (x : X) : Prop :=
  IsNoetherianRing (X.presheaf.stalk x) ∧
    ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x)
      (X.presheaf.stalk x)) n

/-- The ordinary pushforward along the composite of the curve inclusion and the resolution. -/
noncomputable def pushedStructure {X C : Scheme.{u}} (g : C ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward g).obj (SheafOfModules.unit C.ringCatSheaf)

noncomputable local instance (X : Scheme.{u}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard _

/-- Regard a sheaf of modules as an object of the bounded derived category in degree zero. -/
noncomputable def inDegreeZero {X : Scheme.{u}} (M : X.Modules) :
    DerivedCategory.Bounded X.Modules :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj M,
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

/-- The incidence condition on a curve and its selected exceptional component. -/
def MeetsOnly {X Y C : Scheme.{u}} (f : Y ⟶ X) (x : X) (i : C ⟶ Y) (E : Set Y) : Prop :=
  (∃ p : Y, range i ∩ E = {p}) ∧
  ∀ F : Set Y, FiberComponent f x F → F ≠ E → Disjoint (range i) F

/-- Data for a positive answer to the question. -/
structure Example where
  k : Type u
  [field : Field k]
  X : Scheme.{u}
  Y : Scheme.{u}
  C : Scheme.{u}
  D : Scheme.{u}
  base : X ⟶ Spec (CommRingCat.of k)
  integralX : IsIntegral X
  finiteType : LocallyOfFiniteType base
  compactX : CompactSpace X
  separated : IsSeparated base
  x : X
  closedPoint : IsClosed ({x} : Set X)
  dimension : 2 ≤ ringKrullDim (X.presheaf.stalk x)
  gorenstein : gorensteinAt X x
  singular : ¬ IsRegularLocalRing (X.presheaf.stalk x)
  isolated : ∀ z : X, z ≠ x → IsRegularLocalRing (X.presheaf.stalk z)
  f : Y ⟶ X
  integralY : IsIntegral Y
  smoothY : Smooth (f ≫ base)
  proper : IsProper f
  away : IsIso (f ∣_ (⟨{x}ᶜ, closedPoint.isOpen_compl⟩ : X.Opens))
  divisor : ∀ E, FiberComponent f x E →
    ∃ y : Y, closure ({y} : Set Y) = E ∧ Order.coheight y = 1
  i : C ⟶ Y
  j : D ⟶ Y
  closedC : IsClosedImmersion i
  closedD : IsClosedImmersion j
  smoothC : Smooth (i ≫ f ≫ base)
  smoothD : Smooth (j ≫ f ≫ base)
  dimC : ∀ Z ∈ irreducibleComponents C, topologicalKrullDim Z = 1
  dimD : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1
  E₁ : Set Y
  E₂ : Set Y
  component₁ : FiberComponent f x E₁
  component₂ : FiberComponent f x E₂
  distinct : E₁ ≠ E₂
  meetsC : MeetsOnly f x i E₁
  meetsD : MeetsOnly f x j E₂
  iso : Nonempty (inDegreeZero (pushedStructure (i ≫ f)) ≅
    inDegreeZero (pushedStructure (j ≫ f)))

theorem main : Nonempty Example.{u} := by sorry

end OMA.S_mo_445447
