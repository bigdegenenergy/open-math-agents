import Mathlib

/-!
# Günther's trick: a quadratic normal form for a Poisson system

Source: https://mathoverflow.net/questions/496763

The question requests examples of PDE systems to which Günther's idea
of removing derivative loss by a quadratic change of unknown applies.
It does not ask for a single universal proposition. We formalize one
concrete elementary elliptic example of this normal-form mechanism.

For two scalar unknowns on the plane, consider
  Δu = f,  Δv = g + |∇u|².
The substitution w = v - u²/2 transforms this system into
  Δu = f,  Δw = g - uf.
In particular for f = 0 the transformed equations are decoupled linear
Poisson equations, and the original solution is recovered by v = w + u²/2.
The substitution preserves C² regularity and removes the differentiated
unknown from the forcing term. This is an example, not a classification
of every setting in which the method applies.
-/

namespace OMA.S_mo_496763

noncomputable def dx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => u (x, p.2)) p.1

noncomputable def dy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => u (p.1, y)) p.2

noncomputable def lap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun x => u (x, p.2))) p.1 +
    deriv (deriv (fun y => u (p.1, y))) p.2

theorem main : ∀ (u v f g : ℝ × ℝ → ℝ),
    ContDiff ℝ 2 u → ContDiff ℝ 2 v →
    ContDiff ℝ 2 (fun p => v p - u p ^ 2 / 2) ∧
      ((∀ p, lap u p = f p ∧ lap v p = g p + dx u p ^ 2 + dy u p ^ 2) ↔
        (∀ p, lap u p = f p ∧
          lap (fun q => v q - u q ^ 2 / 2) p = g p - u p * f p)) := by sorry

end OMA.S_mo_496763
