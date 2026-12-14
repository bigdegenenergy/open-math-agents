import OMAStatements.S_mo_451119
import Mathlib.Analysis.SpecialFunctions.Exponential

open OMA.S_mo_451119

theorem OMA.solution : type_of% @OMA.S_mo_451119.main := by
  intro d r u h
  let z : ℂ := Complex.I * (@inner ℝ _ _ u h : ℂ)
  have phase (n : ℕ) :
      Complex.exp (Complex.I * (@inner ℝ _ _ u ((n : ℝ) • h) : ℂ)) =
        Complex.exp z ^ n := by
    rw [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1
    dsimp [z]
    ring
  calc
    _ = ∑' n : ℕ, Complex.exp (-(r : ℂ)) *
        (((r : ℂ) * Complex.exp z) ^ n / (n.factorial : ℂ)) := by
      congr 1
      funext n
      rw [phase, mul_pow]
      ring
    _ = Complex.exp (-(r : ℂ)) * Complex.exp ((r : ℂ) * Complex.exp z) := by
      rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      change -(r : ℂ) + (r : ℂ) * Complex.exp z = (r : ℂ) * (Complex.exp z - 1)
      ring
