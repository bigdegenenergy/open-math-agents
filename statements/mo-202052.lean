import Mathlib

/-!
# Grassmannian components in the projection space of a simple C⋆-algebra

Source: https://mathoverflow.net/questions/202052

Part 1 asks whether, if the norm-topological projection space of a simple complex C⋆-algebra
has a connected component homeomorphic to the complex Grassmannian G(k,n), then it has
a connected component homeomorphic to G(k',n) for every k' < k. The Grassmannian is
defined for 0 ≤ k ≤ n, including the endpoints. Its orthogonal projector model uses
self-adjoint idempotent matrices of rank k with their finite-dimensional matrix topology.
-/

namespace OMA.S_mo_202052

/-- A nonzero complex C⋆-algebra with no proper nonzero closed complex two-sided ideal. -/
def IsSimpleCStar (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) →
    (∀ (c : ℂ) (a : A), a ∈ I → c • a ∈ I) → I = ⊥ ∨ I = ⊤

/-- The space of self-adjoint idempotents with the subspace topology. -/
abbrev Projections (A : Type) [Mul A] [Star A] :=
  {p : A // IsStarProjection p}

/-- The complex Grassmannian in the orthogonal projector model. -/
abbrev Grass (k n : ℕ) :=
  {p : Matrix (Fin n) (Fin n) ℂ // IsStarProjection p ∧ p.rank = k}

/-- The projection space has a connected component homeomorphic to G(k,n). -/
def HasGrassComponent (A : Type) [NonUnitalCStarAlgebra A] (k n : ℕ) : Prop :=
  ∃ p : Projections A, Nonempty ((connectedComponent p) ≃ₜ Grass k n)

theorem main :
    ∀ (A : Type) [NonUnitalCStarAlgebra A], IsSimpleCStar A →
      ∀ k n : ℕ, k ≤ n → HasGrassComponent A k n →
        ∀ k' : ℕ, k' < k → HasGrassComponent A k' n := by
  sorry

end OMA.S_mo_202052
