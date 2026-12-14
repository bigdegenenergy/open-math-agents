import Mathlib

/-!
Source: https://mathoverflow.net/questions/429261

For every integer dimension d ≥ 3 and every real β > 0, there is a positive
C² function u on all of ℝᵈ satisfying −Δu + βu = u^((d+2)/(d−2)).
The function varies along every nonzero direction: for each such direction v,
there are x and t with u(x + tv) ≠ u(x). In particular, no coordinate direction
has to be a direction along which a positive solution is constant.
-/

namespace OMA.S_mo_429261

/-- Sum of the second derivatives along the coordinate axes. -/
noncomputable def laplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, deriv (deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1))) 0

theorem main :
    ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β →
      ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧
        (∀ x, -laplacian u x + β * u x =
          (u x) ^ (((d : ℝ) + 2) / ((d : ℝ) - 2))) ∧
        (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
          ∃ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), u (x + t • v) ≠ u x) := by
  sorry

end OMA.S_mo_429261
