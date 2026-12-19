import Mathlib

/-!
# Stationary functions for the Collatz residue equation

Source: https://mathoverflow.net/questions/476598

For the recursion in the post, every positive integer reaches 1 if and only if
every stationary solution with the stated Taylor expansion has the form
`g(x,y) = g(0,y)/(1-x)` for `|x|, |y| < 1`. The author's comment clarifies
that uniqueness is up to multiplication by a function of `y`.

We use the Taylor-series form of the displayed residue equation. For fixed
`y`, write `g(x,y) = ∑ₙ aₙ xⁿ`. The three residue contributions are the series
with terms `a k * x^(2*k+1)`, `a (3*k) * x^(4*k)`, and
`a (6*k+4) * x^(4*k+2)`, for `k ≥ 0`. The second contribution keeps indices divisible
by 3. The weighted sixth-root sum in the third keeps indices congruent to 4
modulo 6. These series also give the value at the removable singularity at 0.
Thus stationarity says that the same function has the series with coefficients
`a n` and the series with coefficients `a (step n)`.
-/

namespace OMA.S_mo_476598

/-- The Collatz step on exponents. The source steps on `2k+2`, `4k+1`, and `4k+3`
send them to `k+1`, `3k+1`, and `6k+5` respectively. The exponent is the integer
minus 1, so exponent 0 represents the fixed point 1. -/
def step (n : ℕ) : ℕ :=
  if n % 2 = 1 then n / 2
  else if n % 4 = 0 then 3 * (n / 4)
  else 6 * (n / 4) + 4

/-- The Taylor-series form of the stationary residue equation on the open bidisk. -/
def Stationary (g : ℂ → ℂ → ℂ) : Prop :=
  ∀ y : ℂ, ‖y‖ < 1 → ∃ a : ℕ → ℂ,
    HasFPowerSeriesOnBall (fun x => g x y) (.ofScalars ℂ a) 0 1 ∧
    HasFPowerSeriesOnBall (fun x => g x y) (.ofScalars ℂ (fun n => a (step n))) 0 1

theorem main :
    (∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0) ↔
    (∀ g : ℂ → ℂ → ℂ, Stationary g →
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → g x y = g 0 y / (1 - x)) := by
  sorry

end OMA.S_mo_476598
