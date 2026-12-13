import Mathlib

/-!
# Switching between consecutive iterates

Source: https://mathoverflow.net/questions/47862/functions-which-form-continuous-curve-with-its-own-iterations

For a continuous real function `f`, a graph that follows the `n`th iterate
to the left of `c` and the `(n+1)`st to the right is continuous at `c`
exactly when `f^[n] c` is a fixed point of `f`.

For the first example in the question, let
`f x = -2 cos (sqrt 2 * arccos ((x - 1) / 2)) + 1`.
At `c = 1 + 2 cos (π / sqrt 2)`, the fourth iterate on the left
and the third iterate on the right form a continuous graph, but the
joined graph as a function of the horizontal coordinate is not
differentiable at `c`. This is the switch examined in the second answer.
-/

namespace OMA.S_mo_47862

/-- Follow the graph of `g` before `c` and the graph of `h` from `c` onward. -/
noncomputable def splice (g h : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x < c then g x else h x

noncomputable def trigMap (x : ℝ) : ℝ :=
  -2 * Real.cos (Real.sqrt 2 * Real.arccos ((x - 1) / 2)) + 1

noncomputable def switchPoint : ℝ :=
  1 + 2 * Real.cos (Real.pi / Real.sqrt 2)

theorem main :
    (∀ (f : ℝ → ℝ), Continuous f → ∀ (n : ℕ) (c : ℝ),
      ContinuousAt (splice (f^[n]) (f^[n + 1]) c) c ↔ f (f^[n] c) = f^[n] c) ∧
    ContinuousAt (splice (trigMap^[4]) (trigMap^[3]) switchPoint) switchPoint ∧
    ¬ DifferentiableAt ℝ (splice (trigMap^[4]) (trigMap^[3]) switchPoint) switchPoint := by
  sorry

end OMA.S_mo_47862
