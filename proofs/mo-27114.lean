import OMAStatements.S_mo_27114
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

open OMA.S_mo_27114
open MeasureTheory

namespace OMA.P_mo_27114

theorem integral_exp_mul_deriv (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (c : ℂ) :
    (∫ x : ℝ, deriv f x * Complex.exp (c * (x : ℂ))) =
      -c * ∫ x : ℝ, f x * Complex.exp (c * (x : ℂ)) := by
  let e (x : ℝ) := Complex.exp (c * (x : ℂ))
  let e' (x : ℝ) := e x * c
  have he (x : ℝ) : HasDerivAt e (e' x) x := by
    simpa [e, e'] using
      (Complex.ofRealCLM.hasDerivAt (x := x) |>.const_mul c).cexp
  have hec : Continuous e := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  have he'c : Continuous e' := hec.mul continuous_const
  have hd (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (hf.differentiable one_ne_zero x).hasDerivAt
  have hi : Integrable (e * deriv f) :=
    (hec.mul hf.continuous_deriv_one).integrable_of_hasCompactSupport hs.deriv.mul_left
  have hi' : Integrable (e' * f) :=
    (he'c.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hif : Integrable (e * f) :=
    (hec.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left
  calc
    (∫ x : ℝ, deriv f x * e x) = ∫ x : ℝ, e x * deriv f x := by
      simp only [mul_comm (deriv f _)]
    _ = -(∫ x : ℝ, e' x * f x) :=
      integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => he x) (fun x _ => hd x)
        hi hi' hif
    _ = -(∫ x : ℝ, c * (f x * e x)) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by dsimp [e']; ring
    _ = -c * ∫ x : ℝ, f x * e x := by rw [integral_const_mul, neg_mul]

end OMA.P_mo_27114

theorem OMA.solution : type_of% @OMA.S_mo_27114.main := by
  intro y hy hs ω
  have hy' : ContDiff ℝ 1 (deriv y) := hy.deriv' (n := 1)
  have hy₁ : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  rw [OMA.P_mo_27114.integral_exp_mul_deriv (deriv y) hy' hs.deriv,
    OMA.P_mo_27114.integral_exp_mul_deriv y hy₁ hs]
  rw [← mul_assoc]
  congr 1
  calc
    -(-Complex.I * (ω : ℂ)) * -(-Complex.I * (ω : ℂ)) =
        (Complex.I * Complex.I) * (ω : ℂ) ^ 2 := by ring
    _ = -((ω : ℂ) ^ 2) := by rw [Complex.I_mul_I, neg_one_mul]
