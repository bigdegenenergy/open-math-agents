import OMAStatements.S_mo_221602

open OMA.S_mo_221602
open MeasureTheory Complex Set
open scoped FourierTransform

namespace OMA.P_mo_221602

lemma kernel (T x : ℝ) (hT : 0 ≤ T) (hx : x ≠ 0) :
    (∫ w in Icc (-(T / (2 * Real.pi))) (T / (2 * Real.pi)),
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x))) =
      1 / (Real.pi : ℂ) * (↑(Real.sin (T * x) / x) : ℂ) := by
  let a := T / (2 * Real.pi)
  have ha : 0 ≤ a := div_nonneg hT (by positivity)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * x)
  have hc : c ≠ 0 := by dsimp [c]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) hx')
  change (∫ w in Icc (-a) a, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x))) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  have he : (fun w : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x))) =
      fun w : ℝ => Complex.exp (c * w) := by
    funext w; congr 1; dsimp [c]; ring
  rw [he, integral_exp_mul_complex hc]
  have hca : c * (a : ℂ) = -((T : ℂ) * x) * Complex.I := by
    dsimp [c, a]
    push_cast
    field_simp
    <;> ring
  have hcb : c * ((-a : ℝ) : ℂ) = ((T : ℂ) * x) * Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, hca]
    ring
  rw [hca, hcb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  dsimp [c]
  field_simp
  <;> ring

end OMA.P_mo_221602

open OMA.P_mo_221602

theorem OMA.solution : type_of% @OMA.S_mo_221602.main := by
  intro f hf hfi hF T hT
  let F : ℝ → ℂ := fun w => ∫ x : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x
  change Integrable F at hF
  have hFF : 𝓕 f = F := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul]
    congr 2
    push_cast
    ring
  have ht : (∫ w, F w) = f 0 := by
    have hh := hfi.fourierInv_fourier_eq (by rw [hFF]; exact hF) (hf.continuousAt (x := (0 : ℝ)))
    rw [Real.fourierInv_eq', hFF] at hh
    simpa using hh
  let a := T / (2 * Real.pi)
  have ha : 0 ≤ a := div_nonneg hT (by positivity)
  have hs : {w : ℝ | a < |w|} = (Icc (-a) a)ᶜ := by
    ext w
    change a < |w| ↔ ¬ (-a ≤ w ∧ w ≤ a)
    rw [← abs_le, not_le]
  change 1 / (Real.pi : ℂ) * (∫ x : ℝ, (↑(Real.sin (T * x) / x) : ℂ) * f x) =
    f 0 - ∫ w in {w : ℝ | a < |w|}, F w
  rw [hs, setIntegral_compl measurableSet_Icc hF, ht, sub_sub_cancel]
  rw [← integral_const_mul]
  let μ : Measure ℝ := volume.restrict (Icc (-a) a)
  have hprod : Integrable (Function.uncurry (fun w x : ℝ =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x)) (μ.prod volume) := by
    haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hbound : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hfi.norm
    apply hbound.mono
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry
      fun_prop
    · filter_upwards with p
      have he : -(2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2) =
          (↑(-2 * Real.pi * p.1 * p.2) : ℂ) * Complex.I := by push_cast; ring
      have hn : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2))‖ = 1 := by
        rw [he, Complex.norm_exp_ofReal_mul_I]
      change ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2)) * f p.2‖ ≤ ‖(1 : ℝ) * ‖f p.2‖‖
      rw [norm_mul, hn]
      simp
  change (∫ x : ℝ, (1 / (Real.pi : ℂ)) * ((↑(Real.sin (T * x) / x) : ℂ) * f x)) =
    ∫ w, (∫ x : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x) ∂μ
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  rw [integral_mul_const]
  change _ = (∫ w in Icc (-a) a, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x))) * f x
  rw [kernel T x hT hx]
  ring
