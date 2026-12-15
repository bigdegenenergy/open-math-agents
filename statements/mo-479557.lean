import Mathlib

/-!
# Finite presentation over a truncated valuation ring

Source: https://mathoverflow.net/questions/479557

Let R be a valuation domain, complete and separated for the π-adic topology
of a nonzero nonunit π. Every commutative algebra over R/(π) that is finitely
generated as an algebra and flat as an R/(π)-module is finitely presented
as an R/(π)-algebra.

The source asks for a direct proof of this claim. It mentions height one as a
case of interest. The claim above applies to all valuation domains satisfying
the stated completeness condition.
-/

namespace OMA.S_mo_479557

/-- The quotient of R by the principal ideal of π. -/
abbrev Truncated (R : Type*) [CommRing R] (π : R) :=
  R ⧸ Ideal.span ({π} : Set R)

theorem main :
    ∀ {R A : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
      (π : R) (_ : π ≠ 0) (_ : ¬ IsUnit π) [IsAdicComplete (Ideal.span ({π} : Set R)) R]
      [CommRing A] [Algebra (Truncated R π) A],
      Algebra.FiniteType (Truncated R π) A → Module.Flat (Truncated R π) A →
      Algebra.FinitePresentation (Truncated R π) A := by
  sorry

end OMA.S_mo_479557
