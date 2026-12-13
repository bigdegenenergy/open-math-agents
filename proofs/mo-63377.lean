import OMAStatements.S_mo_63377
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_63377
open MeasureTheory Set intervalIntegral

namespace OMA.P_mo_63377

theorem integral_sq_bound {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    (∫ x in a..b, u x * v x) ^ 2 ≤
      (∫ x in a..b, u x ^ 2) * (∫ x in a..b, v x ^ 2) := by
  have hquad (t : ℝ) :
      0 ≤ (∫ x in a..b, u x ^ 2) * (t * t) +
        (2 * (∫ x in a..b, u x * v x)) * t + (∫ x in a..b, v x ^ 2) := by
    have h₁ : IntervalIntegrable (fun x => (t * t) * u x ^ 2) volume a b :=
      (continuousOn_const.mul (hu.pow 2)).intervalIntegrable_of_Icc hab
    have h₂ : IntervalIntegrable (fun x => (2 * t) * (u x * v x)) volume a b :=
      (continuousOn_const.mul (hu.mul hv)).intervalIntegrable_of_Icc hab
    have h₃ : IntervalIntegrable (fun x => v x ^ 2) volume a b :=
      (hv.pow 2).intervalIntegrable_of_Icc hab
    calc
      0 ≤ ∫ x in a..b, (t * u x + v x) ^ 2 :=
        integral_nonneg_of_forall hab (fun x => sq_nonneg _)
      _ = ∫ x in a..b, ((t * t) * u x ^ 2 + (2 * t) * (u x * v x)) + v x ^ 2 := by
        apply integral_congr
        intro x hx
        ring
      _ = _ := by
        rw [integral_add (h₁.add h₂) h₃, integral_add h₁ h₂]
        simp only [intervalIntegral.integral_const_mul]
        ring
  have h := discrim_le_zero hquad
  unfold discrim at h
  nlinarith only [h]

end OMA.P_mo_63377

theorem OMA.solution : type_of% @OMA.S_mo_63377.main := by
  intro a b hab f hf hz
  have hF (x : ℝ) : HasDerivAt (antideriv a f) (f x) x :=
    integral_hasDerivAt_right (hf.intervalIntegrable a x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hcF : Continuous (antideriv a f) :=
    continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hFa : antideriv a f a = 0 := integral_same
  have hFb : antideriv a f b = 0 := hz
  have hparts (φ : ℝ → ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ φ x)
      (hc : ContinuousOn φ (Icc a b)) (hcd : ContinuousOn (deriv φ) (Icc a b)) :
      (∫ x in a..b, f x * φ x) = -(∫ x in a..b, antideriv a f x * deriv φ x) := by
    have hφ' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (deriv φ x) x := by
      intro x hx
      rw [min_eq_left hab, max_eq_right hab] at hx
      exact (hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
    have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := antideriv a f) (v := φ) (u' := f) (v' := deriv φ)
      hcF.continuousOn (by simpa only [uIcc_of_le hab] using hc)
      (fun x _ => hF x) hφ' (hf.intervalIntegrable a b)
      (hcd.intervalIntegrable_of_Icc hab)
    rw [hFa, hFb, zero_mul, zero_mul, sub_self, zero_sub] at h
    linarith only [h]
  refine ⟨hFa, hFb, ?_, ?_⟩
  · intro φ hd hc hcd
    refine ⟨hparts φ hd hc hcd, ?_⟩
    rw [hparts φ hd hc hcd, neg_sq]
    exact OMA.P_mo_63377.integral_sq_bound hab hcF.continuousOn hcd
  · let φ := antideriv a (fun x => -antideriv a f x)
    have hφ (x : ℝ) : HasDerivAt φ (-antideriv a f x) x :=
      integral_hasDerivAt_right (hcF.neg.intervalIntegrable a x)
        hcF.neg.aestronglyMeasurable.stronglyMeasurableAtFilter hcF.neg.continuousAt
    have hderiv : deriv φ = fun x => -antideriv a f x :=
      funext (fun x => (hφ x).deriv)
    have hcφ : Continuous φ :=
      continuous_iff_continuousAt.mpr (fun x => (hφ x).continuousAt)
    have hcd : ContinuousOn (deriv φ) (Icc a b) := by
      rw [hderiv]
      exact hcF.neg.continuousOn
    refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
    · simp [hderiv, hFa]
    · simp [hderiv, hFb]
    · rw [hparts φ (fun x _ => (hφ x).differentiableAt) hcφ.continuousOn hcd, hderiv]
      simp only [mul_neg, ← pow_two, intervalIntegral.integral_neg, neg_neg]
    · simp only [hderiv, neg_sq]
