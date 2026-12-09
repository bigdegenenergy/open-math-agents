import OMAStatements.S_mo_483068

open OMA.S_mo_483068

namespace OMA.P_mo_483068

open MeasureTheory Set Filter Topology Real
open scoped FourierTransform SchwartzMap

private lemma phi_hasCompactSupport {φ : ℝ → ℝ} (hφ : Admissible φ) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ.2.2.1

private lemma phi_integrable {φ : ℝ → ℝ} (hφ : Admissible φ) :
    Integrable φ :=
  hφ.1.integrable_of_hasCompactSupport (phi_hasCompactSupport hφ)

private lemma phi_complex_integrable {φ : ℝ → ℝ} (hφ : Admissible φ) :
    Integrable (fun x : ℝ => (φ x : ℂ)) :=
  (phi_integrable hφ).ofReal

private lemma fourier_re_eq {φ : ℝ → ℝ} (hφ : Admissible φ) (t : ℝ) :
    (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re = ∫ x : ℝ, φ x * Real.cos (2 * Real.pi * x * t) := by
  rw [Real.fourier_eq]
  have hint : Integrable (fun x : ℝ => Real.fourierChar (-(inner ℝ x t)) • (φ x : ℂ)) := by
    refine (phi_complex_integrable hφ).norm.mono' ?_ ?_
    · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable).smul
        (Complex.continuous_ofReal.comp hφ.1).aestronglyMeasurable
    · filter_upwards with x
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hre := Complex.reCLM.integral_comp_comm hint
  change Complex.reCLM (∫ x : ℝ, Real.fourierChar (-(inner ℝ x t)) • (φ x : ℂ)) = _
  rw [← hre]
  congr 1
  ext x
  simp only [Complex.reCLM_apply, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  rw [show 2 * Real.pi * -(t * x) = -(2 * Real.pi * x * t) by ring, Real.cos_neg]
  ring

private lemma fourier_re_even {φ : ℝ → ℝ} (hφ : Admissible φ) (t : ℝ) :
    (𝓕 (fun x : ℝ => (φ x : ℂ)) (-t)).re = (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re := by
  rw [fourier_re_eq hφ (-t), fourier_re_eq hφ t]
  congr 1; ext x
  rw [show 2 * Real.pi * x * (-t) = -(2 * Real.pi * x * t) by ring, Real.cos_neg]

private lemma integrableOn_Ioi_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-c * t)) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => -((s / c + 1 / c ^ 2) * Real.exp (-c * s)))
        (t * Real.exp (-c * t)) t := by
    intro t _
    have hc0 : c ≠ 0 := hc.ne'
    have h1 : HasDerivAt (fun s : ℝ => s / c + 1 / c ^ 2) (1 / c) t := by
      simpa using (hasDerivAt_id t |>.div_const c).add_const (1 / c ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      simpa [mul_comm] using (hasDerivAt_id t |>.const_mul (-c)).exp
    have h3 : HasDerivAt (fun s : ℝ => -((s / c + 1 / c ^ 2) * Real.exp (-c * s)))
        (-((1 / c) * Real.exp (-c * t) + (t / c + 1 / c ^ 2) * (Real.exp (-c * t) * (-c)))) t :=
      (h1.mul h2).neg
    rw [show t * Real.exp (-c * t) =
        -((1 / c) * Real.exp (-c * t) + (t / c + 1 / c ^ 2) * (Real.exp (-c * t) * (-c))) by
      field_simp; ring]
    exact h3
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t * Real.exp (-c * t) :=
    fun t ht => mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
  have htend : Tendsto (fun s : ℝ => -((s / c + 1 / c ^ 2) * Real.exp (-c * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s * Real.exp (-c * s)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
    have h2 : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (𝓝 0) := by
      simpa [Real.rpow_zero] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    have h3 : Tendsto (fun s : ℝ => -(s * Real.exp (-c * s) / c + (1 / c ^ 2) * Real.exp (-c * s)))
        atTop (𝓝 (-(0 / c + (1 / c ^ 2) * 0))) :=
      ((h1.div_const c).add (h2.const_mul (1 / c ^ 2))).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at h3
    refine h3.congr (fun s => by ring)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

private lemma integrable_abs_mul_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => |t| * Real.exp (-c * |t|)) := by
  have hpos : IntegrableOn (fun t : ℝ => |t| * Real.exp (-c * |t|)) (Ioi 0) := by
    refine (integrableOn_Ioi_mul_exp hc).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos ht.out]
  have hneg : IntegrableOn (fun t : ℝ => |t| * Real.exp (-c * |t|)) (Iic 0) := by
    have h1 : IntegrableOn (fun t : ℝ => |-t| * Real.exp (-c * |-t|)) (Ioi 0) := by
      simpa [abs_neg] using hpos
    have h2 : IntegrableOn (fun t : ℝ => |t| * Real.exp (-c * |t|)) (Iio 0) := by
      have hset : (fun t : ℝ => -t) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext t; simp
      have h3 := h1.comp_neg
      rw [show -(Ioi (0 : ℝ)) = Iio 0 by ext t; simp] at h3
      simpa using h3
    exact h2.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integral_Ioi_mul_exp_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) * Real.cos (2 * Real.pi * x * t) =
      (a ^ 2 - x ^ 2) / (4 * Real.pi ^ 2 * (a ^ 2 + x ^ 2) ^ 2) := by
  let z : ℂ := 2 * (Real.pi : ℂ) * ((a : ℂ) + Complex.I * (x : ℂ))
  have hz_re : z.re = 2 * Real.pi * a := by
    simp [z, Complex.mul_re, Complex.add_re]
  have hz_re_pos : 0 < z.re := by
    rw [hz_re]; positivity
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hz_re_pos; exact lt_irrefl 0 hz_re_pos
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-2 * Real.pi * a * t) := by
    intro t
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, hz_re]
  have hint_c : IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
    have hc : 0 < 2 * Real.pi * a := by positivity
    refine (integrableOn_Ioi_mul_exp hc).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), hnorm_exp]
      ring_nf; exact le_rfl
  let F : ℝ → ℂ := fun t => -(((t : ℂ) / z + 1 / z ^ 2) * Complex.exp (-z * (t : ℂ)))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F ((t : ℂ) * Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) / z + 1 / z ^ 2) (1 / z) t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).div_const z
      simpa using this.add_const (1 / z ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-z * (s : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      simpa [mul_comm] using this.cexp
    have h3 : HasDerivAt F
        (-((1 / z) * Complex.exp (-z * (t : ℂ)) +
          ((t : ℂ) / z + 1 / z ^ 2) * (Complex.exp (-z * (t : ℂ)) * (-z)))) t :=
      (h1.mul h2).neg
    rw [show (t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        -((1 / z) * Complex.exp (-z * (t : ℂ)) +
          ((t : ℂ) / z + 1 / z ^ 2) * (Complex.exp (-z * (t : ℂ)) * (-z))) by
      field_simp; ring]
    exact h3
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : 0 < 2 * Real.pi * a := by positivity
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-(2 * Real.pi * a) * t)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * Real.pi * a) hc
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * a) * t)) atTop (𝓝 0) := by
      simpa [Real.rpow_zero] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * Real.pi * a) hc
    have hdom : Tendsto (fun t : ℝ =>
        (t / ‖z‖ + 1 / ‖z‖ ^ 2) * Real.exp (-(2 * Real.pi * a) * t)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ =>
          t * Real.exp (-(2 * Real.pi * a) * t) / ‖z‖ +
            (1 / ‖z‖ ^ 2) * Real.exp (-(2 * Real.pi * a) * t))
          atTop (𝓝 (0 / ‖z‖ + (1 / ‖z‖ ^ 2) * 0)) :=
        (h1.div_const ‖z‖).add (h2.const_mul (1 / ‖z‖ ^ 2))
      simp only [zero_div, mul_zero, add_zero] at h3
      exact h3.congr (fun t => by ring)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simp only [F, norm_neg, norm_mul, hnorm_exp]
    have hne : -2 * Real.pi * a * t = -(2 * Real.pi * a) * t := by ring
    rw [hne]
    gcongr
    calc ‖(t : ℂ) / z + 1 / z ^ 2‖
        ≤ ‖(t : ℂ) / z‖ + ‖(1 : ℂ) / z ^ 2‖ := norm_add_le _ _
      _ = t / ‖z‖ + 1 / ‖z‖ ^ 2 := by
          rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ht, norm_one, norm_pow]
  have hval : ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-z * (t : ℂ)) = 1 / z ^ 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_c htend]
    simp [F]
  have hre := congrArg Complex.re hval
  have hcomm := Complex.reCLM.integral_comp_comm hint_c
  change Complex.reCLM (∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-z * (t : ℂ))) =
    (1 / z ^ 2).re at hre
  rw [← hcomm] at hre
  have hrew : (∫ t in Ioi (0 : ℝ), Complex.reCLM ((t : ℂ) * Complex.exp (-z * (t : ℂ)))) =
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) * Real.cos (2 * Real.pi * x * t) := by
    congr 1; ext t
    simp only [Complex.reCLM_apply]
    have hexp : -z * (t : ℂ) = ↑(-2 * Real.pi * a * t) + ↑(-(2 * Real.pi * x * t)) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Real.cos_neg]
    ring
  rw [hrew] at hre
  rw [hre]
  have hden : 0 < a ^ 2 + x ^ 2 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz2_re : (z ^ 2).re = 4 * Real.pi ^ 2 * (a ^ 2 - x ^ 2) := by
    simp [z, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  have hz2_ns : Complex.normSq (z ^ 2) = 16 * Real.pi ^ 4 * (a ^ 2 + x ^ 2) ^ 2 := by
    rw [sq, map_mul]
    have hns : Complex.normSq z = 4 * Real.pi ^ 2 * (a ^ 2 + x ^ 2) := by
      simp [z, Complex.normSq_apply]
      ring
    rw [hns]
    ring
  rw [one_div, Complex.inv_re, hz2_re, hz2_ns]
  field_simp
  ring

private lemma integrable_kernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) := by
  have hint0 : Integrable (fun x : ℝ => (1 + (x / a) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div ha.ne'
  have hint1 : Integrable (fun x : ℝ => (1 / a ^ 2) * (1 + (x / a) ^ 2)⁻¹) :=
    hint0.const_mul (1 / a ^ 2)
  refine hint1.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop (disch := intro x; positivity)
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (a ^ 2 + x ^ 2) ^ 2)]
    have h1 : |a ^ 2 - x ^ 2| ≤ a ^ 2 + x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : (1 / a ^ 2) * (1 + (x / a) ^ 2)⁻¹ = 1 / (a ^ 2 + x ^ 2) := by
      field_simp
    rw [h2]
    calc |a ^ 2 - x ^ 2| / (a ^ 2 + x ^ 2) ^ 2
        ≤ (a ^ 2 + x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 := by gcongr
      _ = 1 / (a ^ 2 + x ^ 2) := by field_simp

private lemma hasDerivAt_x_div_sq_add {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / (a ^ 2 + y ^ 2)) ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) x := by
  have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => a ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (a ^ 2)
  have h0 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  rw [show (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 =
      (1 * (a ^ 2 + x ^ 2) - x * (2 * x)) / (a ^ 2 + x ^ 2) ^ 2 by ring]
  exact h0.div h1 hden

private lemma tendsto_x_div_sq_add_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x / (a ^ 2 + x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, abs_of_pos (by positivity : 0 < a ^ 2 + x ^ 2)]
  rw [div_le_iff₀ (by positivity : 0 < a ^ 2 + x ^ 2)]
  have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  nlinarith [sq_nonneg a, inv_pos.mpr hx]

private lemma tendsto_x_div_sq_add_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x / (a ^ 2 + x ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_x_div_sq_add_atTop ha).comp tendsto_neg_atBot_atTop
  have h2 := h.neg
  simp only [neg_zero] at h2
  refine h2.congr (fun x => by simp only [Function.comp_apply, neg_sq]; ring)

private lemma integral_kernel_eq_zero {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 = 0 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_x_div_sq_add ha) (integrable_kernel ha)
    (tendsto_x_div_sq_add_atBot ha) (tendsto_x_div_sq_add_atTop ha), sub_self]

private lemma integral_Ioi_one_kernel {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (1 : ℝ), (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2 = 1 / (1 + a ^ 2) := by
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt (fun y : ℝ => -(y / (a ^ 2 + y ^ 2)))
        ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2) x := by
    intro x _
    rw [show (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2 = -((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) by ring]
    exact (hasDerivAt_x_div_sq_add ha x).neg
  have hint : IntegrableOn (fun x : ℝ => (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2) (Ioi 1) := by
    have := (integrable_kernel ha).neg.integrableOn (s := Ioi 1)
    exact this.congr_fun (fun x _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have htend : Tendsto (fun y : ℝ => -(y / (a ^ 2 + y ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_x_div_sq_add_atTop ha).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

private lemma integral_Iio_neg_one_kernel {a : ℝ} (ha : 0 < a) :
    ∫ x in Iio (-1 : ℝ), (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2 = 1 / (1 + a ^ 2) := by
  have h1 : ∫ x in Iio (-1 : ℝ), (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2 =
      ∫ x in Ioi (1 : ℝ), ((-x) ^ 2 - a ^ 2) / (a ^ 2 + (-x) ^ 2) ^ 2 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi]
  rw [h1]
  simp only [neg_sq]
  exact integral_Ioi_one_kernel ha

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t)
    (hint : Integrable f) :
    ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
  have h1 : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have h2 : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f t := by
    rw [show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
    simp only [neg_zero, heven]
  rw [h1, h2, two_mul]

private lemma regularized_identity {φ : ℝ → ℝ} (hφ : Admissible φ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
        (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ x : ℝ, (1 - φ x) * ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2) := by
  have hc : 0 < 2 * Real.pi * a := by positivity
  let w : ℝ → ℝ := fun t => |t| * Real.exp (-(2 * Real.pi * a) * |t|)
  have hw_int : Integrable w := integrable_abs_mul_exp hc
  have hF_bd : ∃ C : ℝ, ∀ t : ℝ, |(𝓕 (fun x : ℝ => (φ x : ℂ)) t).re| ≤ C := by
    refine ⟨∫ x : ℝ, |φ x|, fun t => ?_⟩
    rw [fourier_re_eq hφ t]
    calc |∫ x : ℝ, φ x * Real.cos (2 * Real.pi * x * t)|
        ≤ ∫ x : ℝ, |φ x * Real.cos (2 * Real.pi * x * t)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, |φ x| := by
          refine integral_mono ?_ (phi_integrable hφ).abs (fun x => ?_)
          · refine (phi_integrable hφ).norm.mono' ?_ ?_
            · exact (hφ.1.mul (Real.continuous_cos.comp
                (continuous_const.mul continuous_id |>.mul continuous_const))).abs.aestronglyMeasurable
            · filter_upwards with x
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hprod_int : Integrable (fun t : ℝ => w t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re) := by
    obtain ⟨C, hC⟩ := hF_bd
    refine (hw_int.norm.const_mul (max C 0)).mono' ?_ ?_
    · refine (hw_int.aestronglyMeasurable.mul ?_)
      exact (Complex.reCLM.continuous.comp_aestronglyMeasurable hφ.2.2.2.2.2.1.aestronglyMeasurable)
    · filter_upwards with t
      rw [norm_mul, Real.norm_eq_abs, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left ((hC t).trans (le_max_left _ _)) (abs_nonneg _)
  have hlhs_eq : ∫ t : ℝ, w t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re =
      2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
        (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re := by
    have heven : ∀ t : ℝ, w (-t) * (𝓕 (fun x : ℝ => (φ x : ℂ)) (-t)).re =
        w t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re := by
      intro t; simp only [w, abs_neg, fourier_re_even hφ]
    rw [integral_even_eq_two_mul_Ioi heven hprod_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [w, abs_of_pos ht.out]
    ring_nf
  have hfub_int : Integrable (Function.uncurry fun t x : ℝ =>
      w t * (φ x * Real.cos (2 * Real.pi * x * t))) := by
    have hmul : Integrable (fun p : ℝ × ℝ => w p.1 * |φ p.2|) :=
      hw_int.mul_prod (phi_integrable hφ).abs
    refine hmul.mono' ?_ ?_
    · refine ((Continuous.aestronglyMeasurable ?_))
      have hwc : Continuous w :=
        continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      refine (hwc.comp continuous_fst).mul ((hφ.1.comp continuous_snd).mul ?_)
      exact Real.continuous_cos.comp
        ((continuous_const.mul continuous_snd).mul continuous_fst)
    · filter_upwards with ⟨t, x⟩
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      have hw_nn : 0 ≤ w t := mul_nonneg (abs_nonneg t) (Real.exp_pos _).le
      rw [abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hw_nn
  have hswap : ∫ t : ℝ, w t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re =
      ∫ x : ℝ, φ x * (∫ t : ℝ, w t * Real.cos (2 * Real.pi * x * t)) := by
    have h1 : ∀ t : ℝ, w t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re =
        ∫ x : ℝ, w t * (φ x * Real.cos (2 * Real.pi * x * t)) := by
      intro t
      rw [fourier_re_eq hφ t, ← integral_const_mul]
    simp_rw [h1]
    rw [integral_integral_swap hfub_int]
    congr 1; ext x
    rw [← integral_const_mul]
    congr 1; ext t; ring
  have hinner : ∀ x : ℝ, ∫ t : ℝ, w t * Real.cos (2 * Real.pi * x * t) =
      2 * ((a ^ 2 - x ^ 2) / (4 * Real.pi ^ 2 * (a ^ 2 + x ^ 2) ^ 2)) := by
    intro x
    have hint_t : Integrable (fun t : ℝ => w t * Real.cos (2 * Real.pi * x * t)) := by
      refine hw_int.mono' ?_ ?_
      · exact (hw_int.aestronglyMeasurable.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)
          (Real.abs_cos_le_one _)
    have hev : ∀ t : ℝ, w (-t) * Real.cos (2 * Real.pi * x * (-t)) =
        w t * Real.cos (2 * Real.pi * x * t) := by
      intro t
      simp only [w, abs_neg, show 2 * Real.pi * x * (-t) = -(2 * Real.pi * x * t) by ring,
        Real.cos_neg]
    rw [integral_even_eq_two_mul_Ioi hev hint_t]
    congr 1
    rw [← integral_Ioi_mul_exp_cos ha x]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [w, abs_of_pos ht.out]
    ring_nf
  have hmain : ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
      (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re =
      (1 / (4 * Real.pi ^ 2)) * ∫ x : ℝ, φ x * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) := by
    have h2 : 2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
        (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re =
        2 * ((1 / (4 * Real.pi ^ 2)) * ∫ x : ℝ, φ x * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)) := by
      rw [← hlhs_eq, hswap]
      simp_rw [hinner]
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1; ext x; field_simp
    linarith
  rw [hmain]
  congr 1
  have hint_phi_k : Integrable (fun x : ℝ => φ x * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)) := by
    refine (integrable_kernel ha).norm.mono' ?_ ?_
    · exact hφ.1.aestronglyMeasurable.mul (integrable_kernel ha).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ.2.2.2.1 x)
  have hsub := integral_sub hint_phi_k (integrable_kernel ha)
  rw [integral_kernel_eq_zero ha, sub_zero] at hsub
  rw [← hsub]
  congr 1; ext x; ring

private lemma tendsto_regularized_lhs {φ : ℝ → ℝ} (hφ : Admissible φ) :
    Tendsto (fun a : ℝ => ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
        (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re)
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re)) := by
  have hbound_int : IntegrableOn (fun t : ℝ => ‖(t : ℂ) * 𝓕 (fun x : ℝ => (φ x : ℂ)) t‖) (Ioi 0) :=
    hφ.2.2.2.2.2.2.norm.integrableOn
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖(t : ℂ) * 𝓕 (fun x : ℝ => (φ x : ℂ)) t‖) ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with a _
    have hcont : Continuous (fun t : ℝ => Real.exp (-2 * Real.pi * a * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hmeas : AEStronglyMeasurable (fun t : ℝ => t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re)
        (volume.restrict (Ioi 0)) := by
      have h1 : AEStronglyMeasurable
          (fun t : ℝ => Complex.reCLM ((t : ℂ) * 𝓕 (fun x : ℝ => (φ x : ℂ)) t))
          (volume.restrict (Ioi 0)) :=
        Complex.reCLM.continuous.comp_aestronglyMeasurable
          hφ.2.2.2.2.2.2.aestronglyMeasurable.restrict
      refine h1.congr (Eventually.of_forall fun t => ?_)
      simp [Complex.reCLM_apply]
    have h2 := hmeas.mul hcont.aestronglyMeasurable
    refine h2.congr (Eventually.of_forall fun t => by simp only [Pi.mul_apply]; ring)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-2 * Real.pi * a * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpi := Real.pi_pos
      have ha' : 0 < a := ha
      have ht' : 0 < t := ht
      nlinarith [mul_pos hpi ha']
    have ht0 : 0 ≤ t := le_of_lt ht
    calc t * Real.exp (-2 * Real.pi * a * t) * |(𝓕 (fun x : ℝ => (φ x : ℂ)) t).re|
        ≤ t * 1 * |(𝓕 (fun x : ℝ => (φ x : ℂ)) t).re| := by gcongr
      _ = t * |(𝓕 (fun x : ℝ => (φ x : ℂ)) t).re| := by ring
      _ ≤ t * ‖𝓕 (fun x : ℝ => (φ x : ℂ)) t‖ := by
          gcongr; exact Complex.abs_re_le_norm _
      _ = ‖(t : ℂ) * 𝓕 (fun x : ℝ => (φ x : ℂ)) t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 : Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * a * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a : ℝ => Real.exp (-2 * Real.pi * a * t)) :=
        Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds

private lemma one_sub_cos_le_abs (u : ℝ) : 1 - Real.cos u ≤ |u| := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [h1]
  have hsin1 : |Real.sin (u / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2 : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 = |Real.sin (u / 2)| * |Real.sin (u / 2)| := by
    rw [← sq, sq_abs]
  rw [hsq]
  calc 2 * (|Real.sin (u / 2)| * |Real.sin (u / 2)|)
      ≤ 2 * (1 * |u / 2|) := by gcongr
    _ = |u| := by rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma one_sub_cos_le_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [h1]
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (u / 2))]) hsin
  linarith

private lemma one_sub_phi_eq_integral {φ : ℝ → ℝ} (hφ : Admissible φ) (x : ℝ) :
    1 - φ x = ∫ t : ℝ, (1 - Real.cos (2 * Real.pi * x * t)) *
      (𝓕 (fun y : ℝ => (φ y : ℂ)) t).re := by
  have hinv := (Complex.continuous_ofReal.comp hφ.1).fourierInv_fourier_eq
    (phi_complex_integrable hφ) hφ.2.2.2.2.2.1
  have hat : ∀ y : ℝ, φ y =
      ∫ t : ℝ, (Real.fourierChar (inner ℝ y t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t).re := by
    intro y
    have hval := congrArg (fun f : ℝ → ℂ => (f y).re) hinv
    simp only [Function.comp_apply, Complex.ofReal_re] at hval
    rw [← hval, Real.fourierInv_eq]
    have hint : Integrable (fun t : ℝ =>
        Real.fourierChar (inner ℝ y t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t) := by
      refine hφ.2.2.2.2.2.1.norm.mono' ?_ ?_
      · exact (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.smul
          hφ.2.2.2.2.2.1.aestronglyMeasurable
      · filter_upwards with t
        rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hcomm := Complex.reCLM.integral_comp_comm hint
    have heq : (fun v : ℝ => Real.fourierChar (inner ℝ v y) • 𝓕 (Complex.ofReal ∘ φ) v) =
        (fun t : ℝ => Real.fourierChar (inner ℝ y t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t) := by
      ext t; rw [real_inner_comm]; rfl
    rw [heq]
    exact hcomm.symm
  have h0 : (1 : ℝ) = ∫ t : ℝ, (𝓕 (fun z : ℝ => (φ z : ℂ)) t).re := by
    rw [← hφ.2.2.2.2.1, hat 0]
    congr 1; ext t
    simp [Real.fourierChar_apply]
  have havg : φ x = ∫ t : ℝ, Real.cos (2 * Real.pi * x * t) *
      (𝓕 (fun z : ℝ => (φ z : ℂ)) t).re := by
    have hev : φ x = (φ x + φ (-x)) / 2 := by rw [hφ.2.1 x]; ring
    rw [hev, hat x, hat (-x)]
    have hint1 : Integrable (fun t : ℝ =>
        (Real.fourierChar (inner ℝ x t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t).re) := by
      refine hφ.2.2.2.2.2.1.norm.mono' ?_ ?_
      · exact Complex.reCLM.continuous.comp_aestronglyMeasurable
          ((Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.smul
            hφ.2.2.2.2.2.1.aestronglyMeasurable)
      · filter_upwards with t
        rw [Real.norm_eq_abs]
        calc |(Real.fourierChar (inner ℝ x t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t).re|
            ≤ ‖Real.fourierChar (inner ℝ x t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t‖ :=
              Complex.abs_re_le_norm _
          _ = ‖𝓕 (fun z : ℝ => (φ z : ℂ)) t‖ := by
              rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hint2 : Integrable (fun t : ℝ =>
        (Real.fourierChar (inner ℝ (-x) t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t).re) := by
      refine hφ.2.2.2.2.2.1.norm.mono' ?_ ?_
      · exact Complex.reCLM.continuous.comp_aestronglyMeasurable
          ((Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.smul
            hφ.2.2.2.2.2.1.aestronglyMeasurable)
      · filter_upwards with t
        rw [Real.norm_eq_abs]
        calc |(Real.fourierChar (inner ℝ (-x) t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t).re|
            ≤ ‖Real.fourierChar (inner ℝ (-x) t) • 𝓕 (fun z : ℝ => (φ z : ℂ)) t‖ :=
              Complex.abs_re_le_norm _
          _ = ‖𝓕 (fun z : ℝ => (φ z : ℂ)) t‖ := by
              rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    rw [← integral_add hint1 hint2, ← integral_div]
    congr 1; ext t
    simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      mul_one]
    rw [show 2 * Real.pi * (t * -x) = -(2 * Real.pi * (t * x)) by ring, Real.cos_neg, Real.sin_neg,
      show 2 * Real.pi * (t * x) = 2 * Real.pi * x * t by ring]
    ring
  have hint_re : Integrable (fun t : ℝ => (𝓕 (fun z : ℝ => (φ z : ℂ)) t).re) :=
    Complex.reCLM.integrable_comp hφ.2.2.2.2.2.1
  have hint_cos : Integrable (fun t : ℝ =>
      Real.cos (2 * Real.pi * x * t) * (𝓕 (fun z : ℝ => (φ z : ℂ)) t).re) := by
    refine hint_re.norm.mono' ?_ ?_
    · exact (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hint_re.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  conv_lhs => rw [h0, havg]
  rw [← integral_sub hint_re hint_cos]
  congr 1; ext t; ring

private lemma one_sub_phi_isLittleO {φ : ℝ → ℝ} (hφ : Admissible φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x| ≤ δ → 1 - φ x ≤ ε * |x| := by
  intro ε hε
  have htend : Tendsto (fun x : ℝ =>
      ∫ t : ℝ, ((1 - Real.cos (2 * Real.pi * x * t)) / |x|) *
        |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re|)
      (𝓝[≠] 0) (𝓝 0) := by
    have hbound : Integrable (fun t : ℝ =>
        2 * Real.pi * ‖(t : ℂ) * 𝓕 (fun y : ℝ => (φ y : ℂ)) t‖) :=
      hφ.2.2.2.2.2.2.norm.const_mul (2 * Real.pi)
    have h0 : 𝓝 (0 : ℝ) = 𝓝 (∫ _ : ℝ, (0 : ℝ)) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 2 * Real.pi * ‖(t : ℂ) * 𝓕 (fun y : ℝ => (φ y : ℂ)) t‖) ?_ ?_ hbound ?_
    · filter_upwards [self_mem_nhdsWithin] with x _
      exact (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const |x|).aestronglyMeasurable).mul
        (Complex.reCLM.integrable_comp hφ.2.2.2.2.2.1).abs.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x * t)]) hx_pos.le)]
      have h1 : (1 - Real.cos (2 * Real.pi * x * t)) / |x| ≤ 2 * Real.pi * |t| := by
        rw [div_le_iff₀ hx_pos]
        calc 1 - Real.cos (2 * Real.pi * x * t)
            ≤ |2 * Real.pi * x * t| := one_sub_cos_le_abs _
          _ = 2 * Real.pi * |t| * |x| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
      calc (1 - Real.cos (2 * Real.pi * x * t)) / |x| * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re|
          ≤ (2 * Real.pi * |t|) * ‖𝓕 (fun y : ℝ => (φ y : ℂ)) t‖ := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = 2 * Real.pi * ‖(t : ℂ) * 𝓕 (fun y : ℝ => (φ y : ℂ)) t‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    · filter_upwards with t
      have hdom : Tendsto (fun x : ℝ =>
          2 * Real.pi ^ 2 * t ^ 2 * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| * |x|)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (2 * Real.pi ^ 2 * t ^ 2 * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re|)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x * t)]) hx_pos.le)]
      have h1 : (1 - Real.cos (2 * Real.pi * x * t)) / |x| ≤ 2 * Real.pi ^ 2 * t ^ 2 * |x| := by
        rw [div_le_iff₀ hx_pos]
        calc 1 - Real.cos (2 * Real.pi * x * t)
            ≤ (2 * Real.pi * x * t) ^ 2 / 2 := one_sub_cos_le_sq _
          _ = 2 * Real.pi ^ 2 * t ^ 2 * |x| * |x| := by
              have hxx : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
              rw [mul_assoc (2 * Real.pi ^ 2 * t ^ 2), hxx]; ring
      calc (1 - Real.cos (2 * Real.pi * x * t)) / |x| * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re|
          ≤ (2 * Real.pi ^ 2 * t ^ 2 * |x|) * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| := by gcongr
        _ = 2 * Real.pi ^ 2 * t ^ 2 * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| * |x| := by ring
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hdist⟩ := htend ε hε
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [hφ.2.2.2.2.1]
  · have hx_pos : 0 < |x| := abs_pos.mpr hx0
    have hlt : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero]; linarith
    have hbd := hdist hx0 hlt
    rw [Real.dist_eq, sub_zero] at hbd
    have hle : ∫ t : ℝ, ((1 - Real.cos (2 * Real.pi * x * t)) / |x|) *
        |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| ≤ ε := (le_abs_self _).trans hbd.le
    rw [one_sub_phi_eq_integral hφ x]
    have hdiv : (∫ t : ℝ, (1 - Real.cos (2 * Real.pi * x * t)) *
        (𝓕 (fun y : ℝ => (φ y : ℂ)) t).re) / |x| ≤ ε := by
      rw [← integral_div]
      refine (integral_mono ?_ ?_ (fun t => ?_)).trans hle
      · have hint_re : Integrable (fun t : ℝ => (𝓕 (fun z : ℝ => (φ z : ℂ)) t).re) :=
          Complex.reCLM.integrable_comp hφ.2.2.2.2.2.1
        refine (hint_re.norm.const_mul (2 / |x|)).mono' ?_ ?_
        · exact (continuous_id.div_const |x|).comp_aestronglyMeasurable
            ((continuous_const.sub (Real.continuous_cos.comp
              (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
              hint_re.aestronglyMeasurable)
        · filter_upwards with t
          simp only [Real.norm_eq_abs]
          rw [abs_div, abs_mul, abs_of_pos hx_pos,
            abs_of_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x * t)])]
          have h2 : 1 - Real.cos (2 * Real.pi * x * t) ≤ 2 := by
            linarith [Real.neg_one_le_cos (2 * Real.pi * x * t)]
          rw [div_eq_mul_inv, mul_comm (2 / |x|), div_eq_mul_inv]
          calc (1 - Real.cos (2 * Real.pi * x * t)) * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| * |x|⁻¹
              ≤ 2 * |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| * |x|⁻¹ := by gcongr
            _ = |(𝓕 (fun y : ℝ => (φ y : ℂ)) t).re| * (2 * |x|⁻¹) := by ring
      · have hint_re : Integrable (fun t : ℝ => (𝓕 (fun z : ℝ => (φ z : ℂ)) t).re) :=
          Complex.reCLM.integrable_comp hφ.2.2.2.2.2.1
        refine (hint_re.norm.const_mul (2 / |x|)).mono' ?_ ?_
        · exact (((continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).div_const |x|).aestronglyMeasurable.mul
            hint_re.abs.aestronglyMeasurable)
        · filter_upwards with t
          simp only [Real.norm_eq_abs]
          rw [abs_mul, abs_abs, abs_div, abs_of_pos hx_pos,
            abs_of_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x * t)])]
          have h2 : 1 - Real.cos (2 * Real.pi * x * t) ≤ 2 := by
            linarith [Real.neg_one_le_cos (2 * Real.pi * x * t)]
          gcongr
      · rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left (le_abs_self _)
          (div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x * t)]) hx_pos.le)
    exact (div_le_iff₀ hx_pos).mp hdiv

private lemma lower_bound {φ : ℝ → ℝ} (hφ : Admissible φ) :
    1 / (2 * Real.pi ^ 2) ≤ ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re := by
  by_contra hlt
  push_neg at hlt
  set L := ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re
  set gap := 1 / (2 * Real.pi ^ 2) - L
  have hgap : 0 < gap := sub_pos.mpr hlt
  set ε := Real.pi ^ 2 * gap
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := one_sub_phi_isLittleO hφ ε hε
  have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      1 / (2 * Real.pi ^ 2 * (1 + a ^ 2)) - ε / (2 * Real.pi ^ 2) ≤
        ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
          (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re := by
    have hmem : Ioo (0 : ℝ) (min 1 δ) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min one_pos hδ)
    filter_upwards [hmem] with a ⟨ha, ha_lt⟩
    have ha1 : a < 1 := lt_of_lt_of_le ha_lt (min_le_left _ _)
    have haδ : a < δ := lt_of_lt_of_le ha_lt (min_le_right _ _)
    rw [regularized_identity hφ ha]
    let g : ℝ → ℝ := fun x => (1 - φ x) * ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2)
    have hg_int : Integrable g := by
      have hk := (integrable_kernel ha).neg
      refine (hk.norm.const_mul 2).mono' ?_ ?_
      · refine (continuous_const.sub hφ.1).aestronglyMeasurable.mul ?_
        exact hk.aestronglyMeasurable.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply]; ring)
      · filter_upwards with x
        simp only [g, Real.norm_eq_abs, abs_mul]
        have h1 : |1 - φ x| ≤ 2 := by
          have := abs_le.mp (hφ.2.2.2.1 x)
          rw [abs_le]; constructor <;> linarith
        have h2 : |(x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2| =
            |-((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)| := by congr 1; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hsplit1 : ∫ x : ℝ, g x =
        (∫ x in Icc (-1 : ℝ) 1, g x) + ∫ x in (Icc (-1 : ℝ) 1)ᶜ, g x := by
      rw [← setIntegral_union disjoint_compl_right measurableSet_Icc.compl
        hg_int.integrableOn hg_int.integrableOn, union_compl_self, setIntegral_univ]
    have hcompl_eq : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    have houter : ∫ x in (Icc (-1 : ℝ) 1)ᶜ, g x = 2 / (1 + a ^ 2) := by
      rw [hcompl_eq, setIntegral_union (by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.out, hx2.out])
        measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
      have h_ioi : ∫ x in Ioi (1 : ℝ), g x = 1 / (1 + a ^ 2) := by
        rw [← integral_Ioi_one_kernel ha]
        refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        have h0 : φ x = 0 := by
          by_contra hne
          have hmem' : x ∈ Icc (-1 : ℝ) 1 := hφ.2.2.1 hne
          linarith [hx.out, hmem'.2]
        simp [g, h0]
      have h_iio : ∫ x in Iio (-1 : ℝ), g x = 1 / (1 + a ^ 2) := by
        rw [← integral_Iio_neg_one_kernel ha]
        refine setIntegral_congr_fun measurableSet_Iio (fun x hx => ?_)
        have h0 : φ x = 0 := by
          by_contra hne
          have hmem' : x ∈ Icc (-1 : ℝ) 1 := hφ.2.2.1 hne
          linarith [hx.out, hmem'.1]
        simp [g, h0]
      rw [h_iio, h_ioi]; ring
    have hsub_set : Icc (-a) a ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsplit2 : ∫ x in Icc (-1 : ℝ) 1, g x =
        (∫ x in Icc (-a) a, g x) + ∫ x in Icc (-1 : ℝ) 1 \ Icc (-a) a, g x := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Icc.diff measurableSet_Icc) hg_int.integrableOn hg_int.integrableOn,
        union_diff_cancel hsub_set]
    have hmid_nn : 0 ≤ ∫ x in Icc (-1 : ℝ) 1 \ Icc (-a) a, g x := by
      refine setIntegral_nonneg (measurableSet_Icc.diff measurableSet_Icc) (fun x hx => ?_)
      have h1 : 0 ≤ 1 - φ x := by linarith [(abs_le.mp (hφ.2.2.2.1 x)).2]
      have h2 : a ^ 2 ≤ x ^ 2 := by
        have hnot : ¬(-a ≤ x ∧ x ≤ a) := hx.2
        have habs : a < |x| := by
          rw [lt_abs]; by_contra h; push_neg at h; exact hnot ⟨by linarith, h.1⟩
        nlinarith [sq_abs x]
      exact mul_nonneg h1 (div_nonneg (sub_nonneg.mpr h2) (by positivity))
    have hinner_lb : -2 * ε ≤ ∫ x in Icc (-a) a, g x := by
      have hconst : ∫ _ in Icc (-a) a, (-ε / a) = -2 * ε := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        field_simp
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hg_int.integrableOn measurableSet_Icc (fun x hx => ?_)
      have habs : |x| ≤ a := abs_le.mpr hx
      have h1 : 1 - φ x ≤ ε * a :=
        (hsmall x (habs.trans haδ.le)).trans (by gcongr)
      have h1_nn : 0 ≤ 1 - φ x := by linarith [(abs_le.mp (hφ.2.2.2.1 x)).2]
      have h2 : (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 ≤ 1 / a ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x, sq_nonneg a]
      have h2_nn : 0 ≤ (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 := by
        have hsq : x ^ 2 ≤ a ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
        exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)
      have h3 : (1 - φ x) * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) ≤ ε / a := by
        calc (1 - φ x) * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)
            ≤ (ε * a) * (1 / a ^ 2) := mul_le_mul h1 h2 h2_nn (by positivity)
          _ = ε / a := by field_simp
      change -ε / a ≤ (1 - φ x) * ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2)
      have hneg : (1 - φ x) * ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2) =
          -((1 - φ x) * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)) := by ring
      rw [hneg, neg_div]
      linarith
    have htotal : 2 / (1 + a ^ 2) - 2 * ε ≤ ∫ x : ℝ, g x := by
      rw [hsplit1, houter, hsplit2]
      linarith
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    calc 1 / (2 * Real.pi ^ 2 * (1 + a ^ 2)) - ε / (2 * Real.pi ^ 2)
        = (1 / (4 * Real.pi ^ 2)) * (2 / (1 + a ^ 2) - 2 * ε) := by field_simp; ring
      _ ≤ (1 / (4 * Real.pi ^ 2)) * ∫ x : ℝ, g x := by gcongr
  have htend_lb : Tendsto (fun a : ℝ => 1 / (2 * Real.pi ^ 2 * (1 + a ^ 2)) - ε / (2 * Real.pi ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.pi ^ 2) - ε / (2 * Real.pi ^ 2))) := by
    have hc : ContinuousAt (fun a : ℝ => 1 / (2 * Real.pi ^ 2 * (1 + a ^ 2)) - ε / (2 * Real.pi ^ 2)) 0 := by
      fun_prop (disch := positivity)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto htend_lb (tendsto_regularized_lhs hφ) hbound
  have hcontra : 1 / (2 * Real.pi ^ 2) - ε / (2 * Real.pi ^ 2) =
      1 / (2 * Real.pi ^ 2) - gap / 2 := by
    simp only [ε]; field_simp
  rw [hcontra] at hlim
  linarith

private lemma upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, Admissible φ ∧
      ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re <
        1 / (2 * Real.pi ^ 2) + ε := by
  let δ : ℝ := min (1 / 4) ε
  have hδ_pos : 0 < δ := lt_min (by norm_num) hε
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε := min_le_right _ _
  let b : ContDiffBump (0 : ℝ) := ⟨1 - δ, 1, by linarith, by linarith⟩
  let φ : ℝ → ℝ := b
  have hφ_adm : Admissible φ := by
    refine ⟨b.continuous, b.neg, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b.support_eq]
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact abs_le.mp hx.le
    · intro x
      rw [abs_of_nonneg b.nonneg]
      exact b.le_one
    · exact b.one_of_mem_closedBall (by simp [b]; linarith)
    · let ψ : 𝓢(ℝ, ℂ) :=
        (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp b.contDiff)
      let ψhat : 𝓢(ℝ, ℂ) := 𝓕 ψ
      have hcoe : (ψhat : ℝ → ℂ) = 𝓕 (fun x : ℝ => (φ x : ℂ)) := SchwartzMap.fourier_coe ψ
      rw [← hcoe]
      exact ψhat.integrable
    · let ψ : 𝓢(ℝ, ℂ) :=
        (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp b.contDiff)
      let ψhat : 𝓢(ℝ, ℂ) := 𝓕 ψ
      have hcoe : (ψhat : ℝ → ℂ) = 𝓕 (fun x : ℝ => (φ x : ℂ)) := SchwartzMap.fourier_coe ψ
      have hint1 := ψhat.integrable_pow_mul volume 1
      refine hint1.mono' ?_ ?_
      · exact Complex.continuous_ofReal.aestronglyMeasurable.mul
          (by rw [← hcoe]; exact ψhat.continuous.aestronglyMeasurable)
      · filter_upwards with t
        rw [norm_mul, Complex.norm_real, pow_one, hcoe]
  refine ⟨φ, hφ_adm, ?_⟩
  have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * Real.pi * a * t) *
          (𝓕 (fun x : ℝ => (φ x : ℂ)) t).re ≤
        1 / (2 * Real.pi ^ 2) + δ / (2 * Real.pi ^ 2 * (1 - δ) ^ 2) := by
    have hmem : Ioo (0 : ℝ) (1 - δ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with a ⟨ha, ha_lt⟩
    rw [regularized_identity hφ_adm ha]
    let g : ℝ → ℝ := fun x => (1 - φ x) * ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2)
    have hg_int : Integrable g := by
      have hk := (integrable_kernel ha).neg
      refine (hk.norm.const_mul 2).mono' ?_ ?_
      · refine (continuous_const.sub hφ_adm.1).aestronglyMeasurable.mul ?_
        exact hk.aestronglyMeasurable.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply]; ring)
      · filter_upwards with x
        simp only [g, Real.norm_eq_abs, abs_mul]
        have h1 : |1 - φ x| ≤ 2 := by
          have := abs_le.mp (hφ_adm.2.2.2.1 x)
          rw [abs_le]; constructor <;> linarith
        have h2 : |(x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2| =
            |-((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)| := by congr 1; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hsplit1 : ∫ x : ℝ, g x =
        (∫ x in Icc (-1 : ℝ) 1, g x) + ∫ x in (Icc (-1 : ℝ) 1)ᶜ, g x := by
      rw [← setIntegral_union disjoint_compl_right measurableSet_Icc.compl
        hg_int.integrableOn hg_int.integrableOn, union_compl_self, setIntegral_univ]
    have hcompl_eq : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    have houter : ∫ x in (Icc (-1 : ℝ) 1)ᶜ, g x = 2 / (1 + a ^ 2) := by
      rw [hcompl_eq, setIntegral_union (by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.out, hx2.out])
        measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
      have h_ioi : ∫ x in Ioi (1 : ℝ), g x = 1 / (1 + a ^ 2) := by
        rw [← integral_Ioi_one_kernel ha]
        refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        have h0 : φ x = 0 := by
          by_contra hne
          have hmem' : x ∈ Icc (-1 : ℝ) 1 := hφ_adm.2.2.1 hne
          linarith [hx.out, hmem'.2]
        simp [g, h0]
      have h_iio : ∫ x in Iio (-1 : ℝ), g x = 1 / (1 + a ^ 2) := by
        rw [← integral_Iio_neg_one_kernel ha]
        refine setIntegral_congr_fun measurableSet_Iio (fun x hx => ?_)
        have h0 : φ x = 0 := by
          by_contra hne
          have hmem' : x ∈ Icc (-1 : ℝ) 1 := hφ_adm.2.2.1 hne
          linarith [hx.out, hmem'.1]
        simp [g, h0]
      rw [h_iio, h_ioi]; ring
    have houter_le : ∫ x in (Icc (-1 : ℝ) 1)ᶜ, g x ≤ 2 := by
      rw [houter]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg a]
    have hsub_set : Icc (-(1 - δ)) (1 - δ) ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsplit2 : ∫ x in Icc (-1 : ℝ) 1, g x =
        (∫ x in Icc (-(1 - δ)) (1 - δ), g x) +
          ∫ x in Icc (-1 : ℝ) 1 \ Icc (-(1 - δ)) (1 - δ), g x := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Icc.diff measurableSet_Icc) hg_int.integrableOn hg_int.integrableOn,
        union_diff_cancel hsub_set]
    have hinner_zero : ∫ x in Icc (-(1 - δ)) (1 - δ), g x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
      have h1 : φ x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact abs_le.mpr hx)
      simp [g, h1]
    have hdiff_eq : Icc (-1 : ℝ) 1 \ Icc (-(1 - δ)) (1 - δ) =
        Ico (-1 : ℝ) (-(1 - δ)) ∪ Ioc (1 - δ) 1 := by
      ext x; simp only [mem_diff, mem_Icc, mem_union, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        by_cases hx : x < -(1 - δ)
        · exact Or.inl ⟨h1, hx⟩
        · push_neg at hx
          exact Or.inr ⟨by by_contra hle; push_neg at hle; exact hnot ⟨hx, hle⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, fun h => by linarith [h.1]⟩
        · exact ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩
    have hmid_le : ∫ x in Icc (-1 : ℝ) 1 \ Icc (-(1 - δ)) (1 - δ), g x ≤
        2 * δ / (1 - δ) ^ 2 := by
      have hpt : ∀ x ∈ Icc (-1 : ℝ) 1 \ Icc (-(1 - δ)) (1 - δ), g x ≤ 1 / (1 - δ) ^ 2 := by
        intro x hx
        have hnot : ¬(-(1 - δ) ≤ x ∧ x ≤ 1 - δ) := hx.2
        have habs : 1 - δ < |x| := by
          rw [lt_abs]; by_contra h; push_neg at h; exact hnot ⟨by linarith, h.1⟩
        have hx_pos : 0 < |x| := by linarith
        have h1 : 1 - φ x ≤ 1 := by linarith [b.nonneg (x := x)]
        have h2 : 0 ≤ (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2 :=
          div_nonneg (by nlinarith [sq_abs x]) (by positivity)
        have h3 : (x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2 ≤ 1 / (1 - δ) ^ 2 := by
          have h1d : 0 < 1 - δ := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hx2_gt : (1 - δ) ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x]
          have hsub_nn : 0 ≤ x ^ 2 - a ^ 2 := by nlinarith [sq_abs x]
          calc (x ^ 2 - a ^ 2) * (1 - δ) ^ 2
              ≤ (x ^ 2 - a ^ 2) * x ^ 2 := by gcongr
            _ ≤ 1 * (a ^ 2 + x ^ 2) ^ 2 := by
                nlinarith [sq_nonneg (a ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg x)]
        calc g x = (1 - φ x) * ((x ^ 2 - a ^ 2) / (a ^ 2 + x ^ 2) ^ 2) := rfl
          _ ≤ 1 * (1 / (1 - δ) ^ 2) := mul_le_mul h1 h3 h2 (by norm_num)
          _ = 1 / (1 - δ) ^ 2 := one_mul _
      have hmeas_diff : volume (Icc (-1 : ℝ) 1 \ Icc (-(1 - δ)) (1 - δ)) =
          ENNReal.ofReal (2 * δ) := by
        rw [hdiff_eq, measure_union (by
          rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]) measurableSet_Ioc,
          Real.volume_Ico, Real.volume_Ioc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      have hconst : ∫ _ in Icc (-1 : ℝ) 1 \ Icc (-(1 - δ)) (1 - δ), (1 / (1 - δ) ^ 2) =
          2 * δ / (1 - δ) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_diff,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on hg_int.integrableOn
        (integrableOn_const (hs := by rw [hmeas_diff]; exact ENNReal.ofReal_ne_top))
        (measurableSet_Icc.diff measurableSet_Icc) hpt
    have htotal : ∫ x : ℝ, g x ≤ 2 + 2 * δ / (1 - δ) ^ 2 := by
      rw [hsplit1, hsplit2, hinner_zero, zero_add]
      linarith
    calc (1 / (4 * Real.pi ^ 2)) * ∫ x : ℝ, g x
        ≤ (1 / (4 * Real.pi ^ 2)) * (2 + 2 * δ / (1 - δ) ^ 2) := by gcongr
      _ = 1 / (2 * Real.pi ^ 2) + δ / (2 * Real.pi ^ 2 * (1 - δ) ^ 2) := by field_simp; ring
  have hlim := le_of_tendsto (tendsto_regularized_lhs hφ_adm) hbound
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsmall_err : δ / (2 * Real.pi ^ 2 * (1 - δ) ^ 2) < ε := by
    have h1 : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    have h2 : (9 / 16 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
    have h3 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hden : 1 < 2 * Real.pi ^ 2 * (1 - δ) ^ 2 := by nlinarith
    calc δ / (2 * Real.pi ^ 2 * (1 - δ) ^ 2)
        < δ / 1 := by gcongr
      _ = δ := div_one δ
      _ ≤ ε := hδ_le_ε
  linarith

end OMA.P_mo_483068

theorem OMA.solution : type_of% @OMA.S_mo_483068.main :=
  ⟨fun _ h => OMA.P_mo_483068.lower_bound h, OMA.P_mo_483068.upper_bound⟩
