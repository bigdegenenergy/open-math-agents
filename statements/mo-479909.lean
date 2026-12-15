import Mathlib

/-!
# Spanning curves by flat surfaces

Source: https://mathoverflow.net/questions/479909

Does every smooth closed connected curve in real three-dimensional space bound
an immersed surface with zero Gaussian curvature?

Use the period-one lift of a regular parametrization of the closed curve.
The surface is given in collar coordinates: the first coordinate is taken
modulo one and the second lies in the closed half-line. Its only boundary is
the circle at the second coordinate zero. Compactness is not required in the
source question. For the existence question one can use just a collar of the
boundary circle and reparametrize its open end by the half-line. The map is
given by a smooth extension in both variables so ordinary partial derivatives
also describe its derivatives up to the boundary. Immersion is required at
every point of the collar, including its boundary. Self-intersections of the
immersion are allowed.
-/

namespace OMA.S_mo_479909

open scoped ContDiff Matrix

/-- Ambient real three-dimensional space in Cartesian coordinates. -/
abbrev Space := Fin 3 → ℝ

/-- Partial derivative in the periodic coordinate. -/
noncomputable def ds (F : ℝ × ℝ → Space) (p : ℝ × ℝ) : Space :=
  deriv (fun s => F (s, p.2)) p.1

/-- Partial derivative in the inward coordinate. -/
noncomputable def dt (F : ℝ × ℝ → Space) (p : ℝ × ℝ) : Space :=
  deriv (fun t => F (p.1, t)) p.2

/-- The unnormalized normal. It is nonzero exactly when the differential has rank two. -/
noncomputable def normal (F : ℝ × ℝ → Space) (p : ℝ × ℝ) : Space :=
  ds F p ⨯₃ dt F p

/-- For a regular parametrization, this is Gaussian curvature times the
fourth power of the Euclidean length of the unnormalized normal. -/
noncomputable def curvatureNumerator (F : ℝ × ℝ → Space) (p : ℝ × ℝ) : ℝ :=
  (ds (ds F) p ⬝ᵥ normal F p) * (dt (dt F) p ⬝ᵥ normal F p) -
    (ds (dt F) p ⬝ᵥ normal F p) ^ 2

theorem main :
    ∀ (γ : ℝ → Space), ContDiff ℝ ∞ γ → Function.Periodic γ 1 →
    (∀ s, deriv γ s ≠ 0) →
    ∃ F : ℝ × ℝ → Space,
      ContDiff ℝ ∞ F ∧
      (∀ t, Function.Periodic (fun s => F (s, t)) 1) ∧
      (∀ s, F (s, 0) = γ s) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.2 → normal F p ≠ 0 ∧ curvatureNumerator F p = 0) := by
  sorry

end OMA.S_mo_479909
