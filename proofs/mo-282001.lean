import OMAStatements.S_mo_282001
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open OMA.S_mo_282001
open Set MeasureTheory
open scoped Interval

namespace OMA.P_mo_282001

theorem boundary_young {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g v : ℝ) :
    (1 / a) * (g * v) ≤ (b / (2 * a)) * v ^ 2 + (1 / (2 * a * b)) * g ^ 2 := by
  have hd : 0 < 2 * a * b := by positivity
  calc
    _ = (2 * b * g * v) / (2 * a * b) := by
      field_simp
      <;> ring
    _ ≤ (b ^ 2 * v ^ 2 + g ^ 2) / (2 * a * b) := by
      apply (div_le_div_iff_of_pos_right hd).2
      nlinarith [sq_nonneg (b * v - g)]
    _ = _ := by
      field_simp
      <;> ring

end OMA.P_mo_282001

theorem OMA.solution : type_of% @OMA.S_mo_282001.main := by
  intro u f a b c g₀ g₁ ha hb hc hu hf hpde h₀ h₁
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hdu : Differentiable ℝ u := hu.differentiable (by decide)
  have hddu : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hcu := hu.continuous
  have hcdu : Continuous (deriv u) := hu.continuous_deriv (by decide)
  have hd1 : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hcddu := hd1.continuous_deriv_one
  have hprod : IntervalIntegrable (fun x => deriv (deriv u) x * u x) volume 0 1 :=
    (hcddu.mul hcu).intervalIntegrable _ _
  have hsq : IntervalIntegrable (fun x => deriv u x * deriv u x) volume 0 1 :=
    (hcdu.mul hcdu).intervalIntegrable _ _
  have hpot : IntervalIntegrable (fun x => c * (u x) ^ 2) volume 0 1 :=
    (continuous_const.mul (hcu.pow 2)).intervalIntegrable _ _
  have hparts : (∫ x in (0 : ℝ)..1, deriv (deriv u) x * u x) +
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) =
      deriv u 1 * u 1 - deriv u 0 * u 0 := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
      (fun x _ => (hddu x).hasDerivAt) (fun x _ => (hdu x).hasDerivAt)
      (hcddu.intervalIntegrable _ _) (hcdu.intervalIntegrable _ _)
    rw [intervalIntegral.integral_add hprod hsq] at h
    simpa only [pow_two] using h
  have hsource : (∫ x in (0 : ℝ)..1, f x * u x) =
      c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) -
      (∫ x in (0 : ℝ)..1, deriv (deriv u) x * u x) := by
    calc
      _ = ∫ x in (0 : ℝ)..1, c * (u x) ^ 2 - deriv (deriv u) x * u x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h01]
        intro x hx
        change f x * u x = c * (u x) ^ 2 - deriv (deriv u) x * u x
        rw [← hpde x hx]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hpot hprod, intervalIntegral.integral_const_mul]
  have hr₀ : deriv u 0 = (b * u 0 - g₀) / a := by
    apply (eq_div_iff ha.ne').2
    linarith only [h₀, mul_comm (deriv u 0) a]
  have hr₁ : deriv u 1 = (g₁ - b * u 1) / a := by
    apply (eq_div_iff ha.ne').2
    linarith only [h₁, mul_comm (deriv u 1) a]
  have hboundary : deriv u 1 * u 1 - deriv u 0 * u 0 =
      (1 / a) * (g₀ * u 0 + g₁ * u 1) - (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) := by
    rw [hr₀, hr₁]
    ring
  have henergy : (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
      c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) + (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
      (∫ x in (0 : ℝ)..1, f x * u x) + (1 / a) * (g₀ * u 0 + g₁ * u 1) := by
    linarith only [hparts, hsource, hboundary]
  refine ⟨henergy, ?_, ?_, ?_⟩
  · intro hfzero hg₀ hg₁ x hx
    have hz : (∫ t in (0 : ℝ)..1, f t * u t) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le h01]
          exact fun t ht => by simp [hfzero t ht]
        _ = 0 := by simp
    have hs : 0 ≤ (∫ t in (0 : ℝ)..1, (deriv u t) ^ 2) :=
      intervalIntegral.integral_nonneg_of_forall h01 (fun t => sq_nonneg _)
    have hp : 0 ≤ c * (∫ t in (0 : ℝ)..1, (u t) ^ 2) :=
      mul_nonneg hc (intervalIntegral.integral_nonneg_of_forall h01 (fun t => sq_nonneg _))
    have hbpos : 0 < b / a := div_pos hb ha
    have hbound : 0 ≤ (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) :=
      mul_nonneg hbpos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [hz, hg₀, hg₁, zero_mul, add_zero] at henergy
    have hs0 : (∫ t in (0 : ℝ)..1, (deriv u t) ^ 2) = 0 := by linarith
    have hb0 : (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) = 0 := by linarith
    have hstart : u 0 = 0 := by
      have hsum := (mul_eq_zero.mp hb0).resolve_left hbpos.ne'
      nlinarith only [hsum, sq_nonneg (u 1), sq_nonneg (u 0)]
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t = 0 := by
      intro t ht
      by_contra hne
      have hp' := intervalIntegral.integral_pos (a := (0 : ℝ)) (b := 1) zero_lt_one
        (hcdu.pow 2).continuousOn (fun s _ => sq_nonneg (deriv u s))
        ⟨t, ht, sq_pos_of_ne_zero hne⟩
      exact hp'.ne' hs0
    have hux : (∫ t in (0 : ℝ)..x, deriv u t) = u x - u 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hdu t) (hcdu.intervalIntegrable _ _)
    have hz' : (∫ t in (0 : ℝ)..x, deriv u t) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hx.1]
          exact fun t ht => hd0 t ⟨ht.1, ht.2.trans hx.2⟩
        _ = 0 := by simp
    linarith only [hux, hz', hstart]
  · have hy₀ := OMA.P_mo_282001.boundary_young ha hb g₀ (u 0)
    have hy₁ := OMA.P_mo_282001.boundary_young ha hb g₁ (u 1)
    have hhalf : b / a = 2 * (b / (2 * a)) := by
      field_simp
      <;> ring
    rw [hhalf] at henergy
    simp only [mul_add] at henergy ⊢
    linarith only [henergy, hy₀, hy₁]
  · intro x hx
    have heq : deriv (deriv u) x = - f x + c * u x := by
      linarith only [hpde x hx]
    rw [heq]
    simpa only [abs_neg, abs_mul, abs_of_nonneg hc] using abs_add_le (- f x) (c * u x)
