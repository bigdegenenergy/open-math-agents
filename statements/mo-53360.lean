import Mathlib

/-!
Source: https://mathoverflow.net/questions/53360/is-there-a-manifold-structure-on-a-space-of-conformal-maps

For a fixed open subset of the complex plane, the holomorphic maps to the complex plane
with the compact-open topology form a Fréchet space. This gives a global model space for
the manifold asked for in part 1.

The update asks whether the conformal locus on the open unit disk is closed and whether
it contains complex affine subspaces. On every nonempty connected open subset of the
complex plane, this locus is not closed. A full complex affine line through a conformal
map stays in the locus exactly when its direction is constant. Thus translations yield
affine subspaces, and every complex affine subspace in the locus is contained in one
of these translation families.

Conformal means holomorphic with nowhere vanishing derivative, as in the question.
The theorem concerns fixed plane domains. The varying-domain question does not specify
a topology on the collection of maps.
-/

namespace OMA.S_mo_53360

open Set TopologicalSpace

/-- Extend a continuous map on a domain by zero to express differentiability on that domain. -/
noncomputable def extendMap {U : Set ℂ} (f : C(U, ℂ)) (z : ℂ) : ℂ :=
  by
    classical
    exact if h : z ∈ U then f ⟨z, h⟩ else 0

/-- The holomorphic subspace of the continuous maps with the compact-open topology. -/
noncomputable def Holomorphic (U : Set ℂ) : Submodule ℂ C(U, ℂ) where
  carrier := {f | DifferentiableOn ℂ (extendMap f) U}
  zero_mem' := (differentiableOn_const (c := (0 : ℂ))).congr (by
    intro z hz
    simp [extendMap, hz])
  add_mem' := by
    intro f g hf hg
    exact (DifferentiableOn.add hf hg).congr (by
      intro z hz
      simp [extendMap, hz])
  smul_mem' := by
    intro a f hf
    exact (DifferentiableOn.const_smul hf a).congr (by
      intro z hz
      simp [extendMap, hz])

/-- The conformal maps inside the holomorphic subspace. -/
def Conformal (U : Set ℂ) : Set (Holomorphic U) :=
  {f | ∀ z : U, deriv (extendMap f.val) z ≠ 0}

theorem main :
    (∀ U : Set ℂ, IsOpen U →
      CompleteSpace (Holomorphic U) ∧ MetrizableSpace (Holomorphic U) ∧
        IsTopologicalAddGroup (Holomorphic U) ∧ ContinuousSMul ℂ (Holomorphic U) ∧
        LocallyConvexSpace ℝ ((Holomorphic U).restrictScalars ℝ)) ∧
    (∀ U : Set ℂ, IsOpen U → IsConnected U →
      ¬ IsClosed (Conformal U) ∧
        ∀ f ∈ Conformal U, ∀ g : Holomorphic U,
          (∀ a : ℂ, f + a • g ∈ Conformal U) ↔
            ∃ c : ℂ, ∀ z : U, g.val z = c) := by
  sorry

end OMA.S_mo_53360
