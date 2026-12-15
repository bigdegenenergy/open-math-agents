import Mathlib

/-!
Source: https://mathoverflow.net/questions/429811

The author's comment asks: “But are there non-$*$-preserving automorphisms?”
Yes. For every separable infinite-dimensional real Hilbert space, its algebraic
complex Clifford algebra has a complex-algebra automorphism that fails to
preserve the canonical involution. The same automorphism is continuous in the
Clifford C-star norm, so it also answers the question in the post about whether
all continuous algebra automorphisms are Bogoliubov automorphisms. We express
continuity for every ring norm, which includes the C-star norm in the post.

We form the complexification of the real Clifford algebra of the quadratic form
(v mapsto langle v,v
angle), as allowed in the author's clarification.
The involution acts by scalar conjugation and reversal, so real generators are
self-adjoint. The defining relation uses (v otimes w + w otimes v), with
the repeated (w) in the post read as a typo.
-/

namespace OMA.S_mo_429811

open scoped TensorProduct

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable abbrev quadratic : QuadraticForm ℝ H :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ H)

noncomputable abbrev ComplexClifford :=
  ℂ ⊗[ℝ] CliffordAlgebra (quadratic H)

/-- Complex conjugation on scalars and reversal on Clifford monomials. -/
noncomputable def cliffordStar : ComplexClifford H →ₗ[ℝ] ComplexClifford H :=
  TensorProduct.map Complex.conjAe.toLinearMap CliffordAlgebra.reverse

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H], ¬FiniteDimensional ℝ H →
    ∃ f : ComplexClifford H ≃ₐ[ℂ] ComplexClifford H,
      (∃ a, f (cliffordStar H a) ≠ cliffordStar H (f a)) ∧
      (∀ n : RingNorm (ComplexClifford H),
        letI := n.toNormedRing
        Continuous f) := by
  sorry

end OMA.S_mo_429811
