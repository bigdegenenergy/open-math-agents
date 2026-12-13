import OMAStatements.S_mo_424363
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open OMA.S_mo_424363
open MeasureTheory

namespace OMA.P_mo_424363

noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

noncomputable def integrand (b : ℝ) (k : ℕ) (x : ℝ) : ℝ := (x + b) ^ k * gauss x

noncomputable def moment (b : ℝ) (k : ℕ) : ℝ := ∫ x, integrand b k x

lemma integrable_weighted (b : ℝ) (k m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * integrand b k x) := by
  induction k generalizing m with
  | zero =>
    simpa [integrand, gauss] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
        (s := (m : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)))
  | succ k ih =>
    refine ((ih (m + 1)).add ((ih m).const_mul b)).congr ?_
    filter_upwards [] with x
    simp only [integrand, Pi.add_apply, pow_succ]
    ring

lemma integrable_moment (b : ℝ) (k : ℕ) : Integrable (integrand b k) := by
  simpa using integrable_weighted b k 0

lemma gauss_deriv (x : ℝ) : HasDerivAt gauss (-2 * x * gauss x) x := by
  convert (((hasDerivAt_id x).fun_pow 2).neg.exp) using 1
  · rfl
  · simp [gauss]
    ring

lemma gauss_zero (b : ℝ) : moment b 0 = Real.sqrt Real.pi := by
  simpa [moment, integrand, gauss] using integral_gaussian 1

lemma balance (b : ℝ) (k : ℕ) :
    -2 * (moment b (k + 1) - b * moment b k) = -(k * moment b (k - 1)) := by
  have hl : (fun x : ℝ => (x + b) ^ k * (-2 * x * gauss x)) =
      (fun x => -2 * (integrand b (k + 1) x - b * integrand b k x)) := by
    funext x
    simp only [integrand, pow_succ]
    ring
  have hr : (fun x : ℝ => ((k : ℝ) * (x + b) ^ (k - 1)) * gauss x) =
      (fun x => (k : ℝ) * integrand b (k - 1) x) := by
    funext x
    simp [integrand, mul_assoc]
  have hi := (integrable_moment b (k + 1)).sub ((integrable_moment b k).const_mul b)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (x + b) ^ k) (v := gauss)
    (u' := fun x => (k : ℝ) * (x + b) ^ (k - 1)) (v' := fun x => -2 * x * gauss x)
    (fun x _ => by simpa using (((hasDerivAt_id x).add_const b).fun_pow k))
    (fun x _ => gauss_deriv x)
    (by change Integrable (fun x => (x + b) ^ k * (-2 * x * gauss x))
        rw [hl]
        exact hi.const_mul _)
    (by change Integrable (fun x => ((k : ℝ) * (x + b) ^ (k - 1)) * gauss x)
        rw [hr]
        exact (integrable_moment b (k - 1)).const_mul _)
    (integrable_moment b k)
  change (∫ x : ℝ, (x + b) ^ k * (-2 * x * gauss x)) =
    -(∫ x : ℝ, ((k : ℝ) * (x + b) ^ (k - 1)) * gauss x) at h
  rw [hl, hr, integral_const_mul, integral_const_mul,
    integral_sub (integrable_moment b (k + 1)) ((integrable_moment b k).const_mul b),
    integral_const_mul] at h
  exact h

lemma moment_one (b : ℝ) : moment b 1 = b * moment b 0 := by
  have h := balance b 0
  simp only [Nat.cast_zero, zero_mul, neg_zero] at h
  linarith

lemma moment_step (b : ℝ) (n : ℕ) : moment b (n + 2) =
    b * moment b (n + 1) + (↑(n + 1) : ℝ) * moment b n / 2 := by
  have h := balance b (n + 1)
  rw [Nat.add_sub_cancel] at h
  linarith only [h]

lemma hermite_moment (b : ℝ) (n : ℕ) :
    (Real.sqrt Real.pi : ℂ) * physHermite n (Complex.I * (b : ℂ)) =
      (2 * Complex.I) ^ n * (moment b n : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [physHermite, gauss_zero]
  | one =>
    rw [moment_one, gauss_zero]
    simp only [physHermite, pow_one, Complex.ofReal_mul]
    ring
  | more n ih ih' =>
    have hsq : (2 * Complex.I) ^ 2 = -4 := by
      rw [mul_pow, Complex.I_sq]
      norm_num
    rw [physHermite, moment_step, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    calc
      _ = (2 * Complex.I) * (b : ℂ) *
            ((Real.sqrt Real.pi : ℂ) * physHermite (n + 1) (Complex.I * (b : ℂ))) -
          2 * (↑(n + 1) : ℂ) *
            ((Real.sqrt Real.pi : ℂ) * physHermite n (Complex.I * (b : ℂ))) := by ring
      _ = _ := by
        rw [ih, ih', pow_add (2 * Complex.I) n 2, hsq, pow_succ (2 * Complex.I) n]
        ring_nf
        rw [Complex.I_sq]
        ring

end OMA.P_mo_424363

open OMA.P_mo_424363

theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  intro n b
  have hcast (x : ℝ) : (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2)) =
      (integrand b n (x + -b) : ℂ) := by
    simp [integrand, gauss, sub_eq_add_neg]
  simp_rw [hcast]
  rw [integral_add_right_eq_self (fun x : ℝ => (integrand b n x : ℂ)) (-b), integral_complex_ofReal]
  change (moment b n : ℂ) = _
  rw [mul_assoc, hermite_moment, zpow_neg, zpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n (mul_ne_zero (by norm_num) Complex.I_ne_zero)), one_mul]
