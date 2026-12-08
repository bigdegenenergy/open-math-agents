import OMAStatements.S_mo_164427

open OMA.S_mo_164427

namespace OMA.P_mo_164427

open Complex Real Filter Topology Set MeasureTheory
open scoped FourierTransform

lemma cpow_neg_I_mul_of_im_pos {w : ℂ} (hw : 0 < w.im) (s : ℂ) :
    (-I * w) ^ s = (-I) ^ s * w ^ s := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hnw0 : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0
  have hsin_pos : 0 < Real.sin w.arg := by
    have h1 := Complex.norm_mul_sin_arg w
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    nlinarith
  have harg_pos : 0 < w.arg := by
    by_contra hle
    push_neg at hle
    have h2 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg w).le
    linarith
  have harg_lt : w.arg < π := (Complex.arg_le_pi w).lt_of_ne (fun h => by
    rw [h, Real.sin_pi] at hsin_pos
    linarith)
  have hθ_mem : w.arg - π / 2 ∈ Ioc (-π) π := by
    constructor <;> linarith [Real.pi_pos]
  have harg_eq : (-I * w).arg = w.arg - π / 2 := by
    have h1 := Complex.arg_mul_coe_angle (neg_ne_zero.mpr I_ne_zero) hw0
    rw [Complex.arg_neg_I] at h1
    have h2 : ((-I * w).arg : Real.Angle) = ((w.arg - π / 2 : ℝ) : Real.Angle) := by
      rw [h1, ← Real.Angle.coe_add]
      congr 1; ring
    have h3 := congrArg Real.Angle.toReal h2
    rwa [Real.Angle.toReal_coe_eq_self_iff.mpr (Complex.arg_mem_Ioc _),
      Real.Angle.toReal_coe_eq_self_iff.mpr hθ_mem] at h3
  have hnorm_eq : ‖-I * w‖ = ‖w‖ := by simp
  have hlog : Complex.log (-I * w) = Complex.log (-I) + Complex.log w := by
    rw [Complex.log_neg_I, Complex.log, Complex.log, hnorm_eq, harg_eq]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hnw0, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),
    Complex.cpow_def_of_ne_zero hw0, hlog, add_mul, Complex.exp_add]

lemma cpow_of_im_neg {w : ℂ} (hw : w.im < 0) (s : ℂ) :
    1 / w ^ s = cexp (I * π * s) * (1 / (-w) ^ s) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hnw0 : -w ≠ 0 := neg_ne_zero.mpr hw0
  have harg : (-w).arg = w.arg + π := Complex.arg_neg_eq_arg_add_pi_of_im_neg hw
  have hlog : Complex.log w = Complex.log (-w) - π * I := by
    rw [Complex.log, Complex.log, norm_neg, harg]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hnw0, hlog, sub_mul,
    Complex.exp_sub]
  have h1 : cexp (π * I * s) ≠ 0 := Complex.exp_ne_zero _
  have h2 : cexp (Complex.log (-w) * s) ≠ 0 := Complex.exp_ne_zero _
  have h3 : cexp (I * π * s) = cexp (π * I * s) := by ring_nf
  rw [h3]
  field_simp

lemma cpow_neg_ofReal_pos {r : ℝ} (hr : 0 < r) (s : ℂ) :
    1 / (-(r : ℂ)) ^ s = cexp (-I * π * s) * (1 / (r : ℂ) ^ s) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnr0 : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr hr0
  have hlog_neg : Complex.log (-(r : ℂ)) = Real.log r + π * I := by
    rw [Complex.log, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have harg : (-(r : ℂ)).arg = π := by
      rw [← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr)]
    rw [harg]
  have hlog_pos : Complex.log (r : ℂ) = Real.log r := by
    rw [← Complex.ofReal_log hr.le]
  rw [Complex.cpow_def_of_ne_zero hnr0, Complex.cpow_def_of_ne_zero hr0, hlog_neg, hlog_pos,
    add_mul, Complex.exp_add]
  have h1 : cexp (π * I * s) ≠ 0 := Complex.exp_ne_zero _
  have h2 : cexp (↑(Real.log r) * s) ≠ 0 := Complex.exp_ne_zero _
  have h3 : cexp (-I * π * s) = (cexp (π * I * s))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [h3]
  field_simp

lemma norm_one_div_cpow_le {w s : ℂ} (hw : w ≠ 0) :
    ‖1 / w ^ s‖ ≤ Real.exp (|s.im| * π) * ‖w‖ ^ (-s.re) := by
  rw [one_div, norm_inv, Complex.norm_cpow_of_ne_zero hw, inv_div, div_eq_mul_inv,
    Real.rpow_neg (norm_nonneg w)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have harg : |w.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
  calc w.arg * s.im ≤ |w.arg * s.im| := le_abs_self _
    _ = |w.arg| * |s.im| := abs_mul _ _
    _ ≤ π * |s.im| := by gcongr
    _ = |s.im| * π := mul_comm _ _

lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a c : ℝ} (ha : -1 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-c * t)) (Ioi 0) volume := by
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((a + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ a) (Ioi 0) volume := by
    have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t) * t ^ a) 0 hc).mpr
      (by simpa [add_sub_cancel_right] using hG)
    simpa [mul_zero] using h1
  have hconst := hcomp.const_mul (c ^ (-a))
  refine IntegrableOn.congr_fun hconst (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [Real.mul_rpow hc.le ht0.le]
  have hc0 : c ^ a ≠ 0 := (Real.rpow_pos_of_pos hc a).ne'
  rw [Real.rpow_neg hc.le]
  have hneg : -(c * t) = -c * t := by ring
  rw [hneg]
  field_simp [hc0]

lemma integral_cpow_mul_cexp_neg_ofReal {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(r : ℂ) * t) = Complex.Gamma s / (r : ℂ) ^ s := by
  have hG := Complex.Gamma_eq_integral hs
  rw [Complex.GammaIntegral] at hG
  have hsub : ∫ t in Ioi (0 : ℝ), ((r * t : ℝ) : ℂ) ^ (s - 1) * cexp (-(r * t : ℝ)) =
      (r : ℂ)⁻¹ * Complex.Gamma s := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-(u : ℝ))) 0 hr
    rw [mul_zero, Complex.real_smul, ofReal_inv] at h1
    rw [h1, hG]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hmul : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * cexp (-(r : ℂ) * t) =
      (r : ℂ) ^ (1 - s) * (((r * t : ℝ) : ℂ) ^ (s - 1) * cexp (-(r * t : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le ht0.le, ← mul_assoc, ← mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    have h1 : (1 - s) + (s - 1) = 0 := by ring
    rw [h1, Complex.cpow_zero, one_mul]
    congr 2
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hmul, integral_const_mul, hsub, ← mul_assoc]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show (r : ℂ)⁻¹ = (r : ℂ) ^ (-1 : ℂ) by rw [Complex.cpow_neg_one],
    ← Complex.cpow_add _ _ hr0, show (1 - s) + (-1 : ℂ) = -s by ring,
    Complex.cpow_neg, div_eq_inv_mul]

lemma integral_cpow_mul_cexp_neg {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-w * t) = Complex.Gamma s / w ^ s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let f : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-z * t)
  let g : ℂ → ℂ := fun z => Complex.Gamma s / z ^ s
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      nlinarith [hx', hy']
    · nlinarith [hx', hy']
  have hf_diff : DifferentiableOn ℂ f U := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    set ε : ℝ := z₀.re / 2 with hε_def
    have hε_pos : 0 < ε := half_pos hz₀_pos
    have hball_sub : ∀ z ∈ Metric.ball z₀ ε, ε < z.re := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have := abs_lt.mp (lt_of_le_of_lt hre hz)
      linarith
    have hF_meas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-z * t))
          (volume.restrict (Ioi 0)) := by
      refine Filter.Eventually.of_forall fun z => ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul ?_ ?_
      · exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0.ne')).comp
          continuousAt_id
      · fun_prop
    have hF_int : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-z₀ * t))
        (volume.restrict (Ioi 0)) := by
      have hdom : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-ε * t)) (Ioi 0) volume :=
        integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hε_pos
      refine hdom.mono' (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
      gcongr
      linarith [hε_def]
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ => -(t : ℂ) * ((t : ℂ) ^ (s - 1) * cexp (-z₀ * t)))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.mul ?_ (by fun_prop))
      exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0.ne')).comp
        continuousAt_id
    have hbound_int : Integrable (fun t : ℝ => t ^ s.re * Real.exp (-ε * t))
        (volume.restrict (Ioi 0)) :=
      integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hε_pos
    have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ ε,
        ‖-(t : ℂ) * ((t : ℂ) ^ (s - 1) * cexp (-z * t))‖ ≤ t ^ s.re * Real.exp (-ε * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := ht
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
      rw [← mul_assoc, ← Real.rpow_one_add' ht0.le (by linarith : 1 + (s.re - 1) ≠ 0)]
      have h1 : 1 + (s.re - 1) = s.re := by ring
      rw [h1]
      gcongr
      linarith [hball_sub z hz]
    have hderiv : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ ε,
        HasDerivAt (fun w => (t : ℂ) ^ (s - 1) * cexp (-w * t))
          (-(t : ℂ) * ((t : ℂ) ^ (s - 1) * cexp (-z * t))) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
      have hd1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have hd2 : HasDerivAt (fun w : ℂ => cexp (-w * t)) (cexp (-z * t) * -(t : ℂ)) z :=
        hd1.cexp
      have hd3 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (s - 1) * cexp (-w * t))
          ((t : ℂ) ^ (s - 1) * (cexp (-z * t) * -(t : ℂ))) z :=
        hd2.const_mul ((t : ℂ) ^ (s - 1))
      have heq' : (t : ℂ) ^ (s - 1) * (cexp (-z * t) * -(t : ℂ)) =
          -(t : ℂ) * ((t : ℂ) ^ (s - 1) * cexp (-z * t)) := by ring
      rwa [heq'] at hd3
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t => -(t : ℂ) * ((t : ℂ) ^ (s - 1) * cexp (-z * t)))
      (Metric.ball_mem_nhds z₀ hε_pos) hF_meas hF_int hF'_meas hbound hbound_int hderiv
    exact hres.2.differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Or.inl hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hslit
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_const _).div ?_ (by simp [Complex.cpow_def_of_ne_zero hz0])
    exact (differentiableAt_id).cpow_const hslit
  have hf_an : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hWopen, h1W, hWV⟩ := hV
    rw [Metric.isOpen_iff] at hWopen
    obtain ⟨δ, hδ, hball⟩ := hWopen 1 h1W
    refine ⟨((1 + δ / 2 : ℝ) : ℂ), ?_, ?_⟩
    · refine hWV ⟨hball ?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq]
        have : ((1 + δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        linarith
    · exact integral_cpow_mul_cexp_neg_ofReal hs (by linarith)
  have heq : EqOn f g U :=
    hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn (by show (0 : ℝ) < (1 : ℂ).re; simp) hfreq
  exact heq hw

lemma summable_rpow_mul_exp_neg_nat {p c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * (n + 1 : ℕ))) := by
  set r : ℝ := Real.exp (-c / 2) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).comp_injective Nat.succ_injective
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-(c / 2) * (n + 1 : ℕ)))
      atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c / 2) (half_pos hc)
    have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact h1.comp h2
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * (n + 1 : ℕ)) := by positivity
  rw [Real.norm_of_nonneg hpos.le]
  have hexp : Real.exp (-c * (n + 1 : ℕ)) =
      Real.exp (-(c / 2) * (n + 1 : ℕ)) * r ^ (n + 1) := by
    rw [hr_def, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [hexp, ← mul_assoc]
  calc ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-(c / 2) * (n + 1 : ℕ)) * r ^ (n + 1)
      ≤ 1 * r ^ (n + 1) := mul_le_mul_of_nonneg_right hn.le (by positivity)
    _ = r ^ (n + 1) := one_mul _

lemma summable_int_one_div_cpow {ζ s : ℂ} (hζ : ∀ m : ℤ, ζ + m ≠ 0) (hs : 1 < s.re) :
    Summable (fun m : ℤ => 1 / (ζ + m) ^ s) := by
  have hs_nat : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  have hs_int : Summable (fun m : ℤ => ((|m| : ℝ) ^ s.re)⁻¹) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa [abs_of_nonneg] using hs_nat
    · refine hs_nat.congr (fun n => ?_)
      simp
  have hC : 0 ≤ Real.exp (|s.im| * π) * 2 ^ s.re := by positivity
  refine Summable.of_norm_bounded_eventually (hs_int.mul_left (Real.exp (|s.im| * π) * 2 ^ s.re)) ?_
  rw [Filter.eventually_cofinite]
  have hfin : {m : ℤ | (|m| : ℝ) ≤ 2 * ‖ζ‖}.Finite := by
    have hsub : {m : ℤ | (|m| : ℝ) ≤ 2 * ‖ζ‖} ⊆ Set.Icc (-⌈2 * ‖ζ‖⌉) (⌈2 * ‖ζ‖⌉) := by
      intro m hm
      have h1 : (|m| : ℝ) ≤ (⌈2 * ‖ζ‖⌉ : ℤ) := le_trans hm (Int.le_ceil _)
      have h2 : |m| ≤ ⌈2 * ‖ζ‖⌉ := by exact_mod_cast h1
      exact abs_le.mp h2
    exact (Set.finite_Icc _ _).subset hsub
  refine hfin.subset ?_
  intro m hm
  simp only [mem_setOf_eq, not_le] at hm ⊢
  by_contra hlt
  push_neg at hlt
  have hnorm_ge : (|m| : ℝ) / 2 ≤ ‖ζ + m‖ := by
    have h1 : ‖(m : ℂ)‖ - ‖ζ‖ ≤ ‖ζ + m‖ := by
      have := norm_sub_norm_le (m : ℂ) (-ζ)
      simpa [sub_neg_eq_add, add_comm] using this
    have hm_norm : ‖(m : ℂ)‖ = (|m| : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hm_pos : 0 < (|m| : ℝ) := by linarith [norm_nonneg ζ]
  have hbound : ‖1 / (ζ + m) ^ s‖ ≤ Real.exp (|s.im| * π) * 2 ^ s.re * ((|m| : ℝ) ^ s.re)⁻¹ := by
    refine (norm_one_div_cpow_le (hζ m)).trans ?_
    rw [Real.rpow_neg (norm_nonneg _), mul_assoc]
    gcongr
    have hpow : ((|m| : ℝ) / 2) ^ s.re ≤ ‖ζ + m‖ ^ s.re :=
      Real.rpow_le_rpow (by positivity) hnorm_ge (by linarith)
    have hpow_pos : 0 < ((|m| : ℝ) / 2) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
    have hinv := inv_anti₀ hpow_pos hpow
    rw [Real.div_rpow hm_pos.le (by norm_num), inv_div, div_eq_mul_inv] at hinv
    exact hinv
  linarith

set_option maxHeartbeats 800000 in
lemma lipschitz_summation {ζ s : ℂ} (hζ : 0 < ζ.im) (hs : 2 < s.re) :
    ∑' m : ℤ, 1 / (ζ + m) ^ s =
      (2 * π * (-I) ^ s / Complex.Gamma s) *
        ∑' k : ℕ, ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) *
          cexp (2 * π * I * ζ * (k + 1 : ℕ)) := by
  have hs1 : 0 < (s - 1).re := by simp; linarith
  have hs0 : 0 < s.re := by linarith
  have hs1_ne : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  let h : ℝ → ℂ := fun t => ((max (2 * π * t) 0 : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * ζ * t)
  have hh_cont : Continuous h := by
    refine Continuous.mul ?_ (by fun_prop)
    have hc1 : Continuous (fun t : ℝ => max (2 * π * t) 0) :=
      (continuous_const.mul continuous_id).max continuous_const
    exact (Complex.continuous_ofReal_cpow_const hs1).comp hc1
  let hC : C(ℝ, ℂ) := ⟨h, hh_cont⟩
  have hh_nonpos : ∀ t : ℝ, t ≤ 0 → h t = 0 := by
    intro t ht
    have hmax : max (2 * π * t) 0 = 0 :=
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
    simp [h, hmax, Complex.zero_cpow hs1_ne]
  have hh_pos : ∀ t : ℝ, 0 < t →
      h t = ((2 * π * t : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * ζ * t) := by
    intro t ht
    have hmax : max (2 * π * t) 0 = 2 * π * t := max_eq_left (by positivity)
    simp [h, hmax]
  have hnorm_pos : ∀ t : ℝ, 0 < t →
      ‖h t‖ = (2 * π * t) ^ (s.re - 1) * Real.exp (-2 * π * ζ.im * t) := by
    intro t ht
    rw [hh_pos t ht, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.norm_exp]
    simp only [Complex.sub_re, Complex.one_re]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(hC.comp (ContinuousMap.addRight n)).restrict K‖ := by
    intro K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    set M : ℝ := max R 0 + 1 with hM_def
    have hM_pos : 0 < M := by linarith [le_max_right R 0]
    have hK_le : ∀ x ∈ K, |x| ≤ M := by
      intro x hx
      have hx' := hR hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
      linarith [le_max_left R 0]
    refine Summable.of_nat_of_neg ?_ ?_
    · have hdom : Summable (fun n : ℕ =>
          ((2 * π * (1 + M)) ^ (s.re - 1) * Real.exp (2 * π * ζ.im * (M + 1))) *
            (((n + 1 : ℕ) : ℝ) ^ (s.re - 1) * Real.exp (-(2 * π * ζ.im) * (n + 1 : ℕ)))) :=
        (summable_rpow_mul_exp_neg_nat (p := s.re - 1) (c := 2 * π * ζ.im)
          (by positivity)).mul_left _
      refine Summable.of_norm_bounded_eventually_nat hdom ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil M + 2)] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ⟨x, hx⟩
      have hxM : |x| ≤ M := hK_le x hx
      have hxn_pos : 0 < x + (n : ℝ) := by
        have h1 : M ≤ (n : ℝ) - 1 := by
          have : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
          have : (Nat.ceil M : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        linarith [(abs_le.mp hxM).1]
      have hxn_le : x + (n : ℝ) ≤ (1 + M) * ((n + 1 : ℕ) : ℝ) := by
        have hx1 : x ≤ M := (abs_le.mp hxM).2
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        push_cast
        nlinarith
      have hxn_ge : ((n + 1 : ℕ) : ℝ) - (M + 1) ≤ x + (n : ℝ) := by
        have hx1 : -M ≤ x := (abs_le.mp hxM).1
        push_cast
        linarith
      show ‖h (x + (n : ℝ))‖ ≤ _
      rw [hnorm_pos (x + (n : ℝ)) hxn_pos]
      have hrpow_le : (2 * π * (x + (n : ℝ))) ^ (s.re - 1) ≤
          (2 * π * (1 + M)) ^ (s.re - 1) * ((n + 1 : ℕ) : ℝ) ^ (s.re - 1) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        nlinarith [Real.pi_pos]
      have hexp_le : Real.exp (-2 * π * ζ.im * (x + (n : ℝ))) ≤
          Real.exp (2 * π * ζ.im * (M + 1)) * Real.exp (-(2 * π * ζ.im) * ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hx1 : -M ≤ x := (abs_le.mp hxM).1
        push_cast
        have hpos : 0 < 2 * π * ζ.im := by positivity
        nlinarith
      calc (2 * π * (x + (n : ℝ))) ^ (s.re - 1) * Real.exp (-2 * π * ζ.im * (x + (n : ℝ)))
          ≤ ((2 * π * (1 + M)) ^ (s.re - 1) * ((n + 1 : ℕ) : ℝ) ^ (s.re - 1)) *
              (Real.exp (2 * π * ζ.im * (M + 1)) * Real.exp (-(2 * π * ζ.im) * ((n + 1 : ℕ) : ℝ))) := by
                gcongr
        _ = (2 * π * (1 + M)) ^ (s.re - 1) * Real.exp (2 * π * ζ.im * (M + 1)) *
              (((n + 1 : ℕ) : ℝ) ^ (s.re - 1) * Real.exp (-(2 * π * ζ.im) * ((n + 1 : ℕ) : ℝ))) := by
                ring
    · refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil M + 2)) fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [norm_eq_zero]
      ext ⟨x, hx⟩
      have hxM : |x| ≤ M := hK_le x hx
      have hxn : x + (-(n : ℤ) : ℝ) ≤ 0 := by
        have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
        have h2 : (Nat.ceil M : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast
        linarith [(abs_le.mp hxM).2]
      simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
        ContinuousMap.coe_zero, Pi.zero_apply, hC, ContinuousMap.coe_mk]
      exact hh_nonpos _ (by simpa using hxn)
  have h𝓕 : ∀ m : ℤ, 𝓕 h (m : ℝ) =
      (Complex.Gamma s / (2 * π * (-I) ^ s)) * (1 / (ζ - m) ^ s) := by
    intro m
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hint_eq : ∫ v : ℝ, cexp (↑(-2 * π * v * (m : ℝ)) * I) • h v =
        ∫ v in Ioi (0 : ℝ), ((2 * π * v : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * (ζ - m) * v) := by
      have hsupp : ∫ v : ℝ, cexp (↑(-2 * π * v * (m : ℝ)) * I) • h v =
          ∫ v in Ioi (0 : ℝ), cexp (↑(-2 * π * v * (m : ℝ)) * I) • h v := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => ?_)
        have hv' : v ≤ 0 := not_lt.mp hv
        simp [hh_nonpos v hv']
      rw [hsupp]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
      rw [smul_eq_mul, hh_pos v hv, ← mul_assoc, mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hint_eq]
    have hsub : ∫ v in Ioi (0 : ℝ), ((2 * π * v : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * (ζ - m) * v) =
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-(-I * (ζ - m)) * u) := by
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-(-I * (ζ - m)) * u)) 0 (by positivity : 0 < 2 * π)
      rw [mul_zero, Complex.real_smul, ofReal_inv] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
      congr 2
      push_cast
      ring
    rw [hsub]
    have hw_im : 0 < (ζ - m).im := by simp [hζ]
    have hw_re : 0 < (-I * (ζ - m)).re := by
      simp [Complex.mul_re, hζ]
    rw [integral_cpow_mul_cexp_neg hs0 hw_re, cpow_neg_I_mul_of_im_pos hw_im s]
    push_cast
    ring
  have h_sum : Summable (fun m : ℤ => 𝓕 (hC : ℝ → ℂ) m) := by
    have hζ_ne : ∀ m : ℤ, ζ + m ≠ 0 := fun m hm => by
      have := congrArg Complex.im hm
      simp at this
      linarith
    have hs_neg : Summable (fun m : ℤ => 1 / (ζ - m) ^ s) := by
      have h1 := (summable_int_one_div_cpow (s := s) hζ_ne (by linarith)).comp_injective neg_injective
      refine h1.congr (fun m => ?_)
      simp [sub_eq_add_neg]
    refine (hs_neg.mul_left (Complex.Gamma s / (2 * π * (-I) ^ s))).congr (fun m => ?_)
    exact (h𝓕 m).symm
  have hP := Real.tsum_eq_tsum_fourier h_norm h_sum 0
  have hLHS : ∑' m : ℤ, hC (0 + (m : ℝ)) =
      ∑' k : ℕ, ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * ζ * (k + 1 : ℕ)) := by
    have h0 : (fun m : ℤ => hC (0 + (m : ℝ))) = fun m : ℤ => h (m : ℝ) := by
      ext m; simp [hC]
    rw [h0]
    have hsum_nat : Summable (fun k : ℕ => h ((k + 1 : ℕ) : ℝ)) := by
      refine Summable.of_norm ?_
      have hdom := (summable_rpow_mul_exp_neg_nat (p := s.re - 1) (c := 2 * π * ζ.im)
        (by positivity)).mul_left ((2 * π) ^ (s.re - 1))
      refine hdom.congr (fun k => ?_)
      rw [hnorm_pos _ (by positivity)]
      rw [show (2 * π * ((k + 1 : ℕ) : ℝ)) ^ (s.re - 1) =
          (2 * π) ^ (s.re - 1) * ((k + 1 : ℕ) : ℝ) ^ (s.re - 1) from
        Real.mul_rpow (by positivity) (by positivity)]
      rw [show -(2 * π * ζ.im) * ((k + 1 : ℕ) : ℝ) = -2 * π * ζ.im * ((k + 1 : ℕ) : ℝ) by ring]
      ring
    have hsum_int : Summable (fun m : ℤ => h (m : ℝ)) := by
      refine Summable.of_nat_of_neg ?_ ?_
      · exact (summable_nat_add_iff 1).mp (by simpa using hsum_nat)
      · exact summable_zero.congr (fun k : ℕ =>
          (hh_nonpos _ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).symm)
    rw [← tsum_nat_add_neg_add_one hsum_int]
    have hstrip : (∑' k : ℕ, (h ((k : ℤ) : ℝ) + h (((-((k : ℤ) + 1) : ℤ)) : ℝ))) =
        ∑' k : ℕ, h ((k : ℤ) : ℝ) := by
      refine tsum_congr (fun k => ?_)
      have h0' : h (((-((k : ℤ) + 1) : ℤ)) : ℝ) = 0 :=
        hh_nonpos _ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [h0', add_zero]
    rw [hstrip]
    have hnat0 : Summable (fun k : ℕ => h ((k : ℤ) : ℝ)) :=
      hsum_int.comp_injective Int.ofNat_injective
    rw [hnat0.tsum_eq_zero_add, Nat.cast_zero, Int.cast_zero, hh_nonpos 0 le_rfl, zero_add]
    refine tsum_congr (fun k => ?_)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    simpa using hh_pos ((k + 1 : ℕ) : ℝ) hk_pos
  have hRHS : ∑' m : ℤ, 𝓕 (hC : ℝ → ℂ) m * fourier m ((0 : ℝ) : UnitAddCircle) =
      (Complex.Gamma s / (2 * π * (-I) ^ s)) * ∑' m : ℤ, 1 / (ζ + m) ^ s := by
    have hf0 : ∀ m : ℤ, fourier m ((0 : ℝ) : UnitAddCircle) = 1 := fun m => by simp
    simp_rw [hf0, mul_one]
    change ∑' m : ℤ, 𝓕 h (m : ℝ) = _
    simp_rw [h𝓕, tsum_mul_left]
    congr 1
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr (fun m => ?_)
    simp [sub_eq_add_neg]
  rw [hLHS, hRHS] at hP
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hc_ne : 2 * (π : ℂ) * (-I) ^ s ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero)]
    exact Complex.exp_ne_zero _
  have hmul := congrArg (fun x => (2 * π * (-I) ^ s / Complex.Gamma s) * x) hP
  rw [← mul_assoc, div_mul_div_cancel₀ hG_ne, div_self hc_ne, one_mul] at hmul
  exact hmul.symm

lemma summable_prod_lattice {τ z s : ℂ} (hτ : 0 < τ.im) (hz : ∀ m n : ℤ, z ≠ m + n * τ)
    (hs : 2 < s.re) :
    Summable (fun p : ℤ × ℤ => 1 / (z + p.1 + p.2 * τ) ^ s) := by
  have hz_ne : ∀ p : ℤ × ℤ, z + p.1 + p.2 * τ ≠ 0 := by
    intro ⟨m, n⟩ h
    apply hz (-m) (-n)
    push_cast
    linear_combination h
  set c : ℝ := min (τ.im / 2) (τ.im / (2 * (τ.im + |τ.re|))) with hc_def
  have hc_pos : 0 < c := by
    refine lt_min (half_pos hτ) ?_
    exact div_pos hτ (by linarith [abs_nonneg τ.re])
  have hlattice : ∀ m n : ℤ, c * ((|m| : ℝ) + (|n| : ℝ)) ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ := by
    intro m n
    have him : |(n : ℝ)| * τ.im ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ := by
      have h1 : ((m : ℂ) + (n : ℂ) * τ).im = (n : ℝ) * τ.im := by simp
      have h2 := Complex.abs_im_le_norm ((m : ℂ) + (n : ℂ) * τ)
      rw [h1, abs_mul, abs_of_pos hτ] at h2
      exact h2
    have hre : |(m : ℝ)| ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ + |(n : ℝ)| * |τ.re| := by
      have h1 : ((m : ℂ) + (n : ℂ) * τ).re = (m : ℝ) + (n : ℝ) * τ.re := by simp
      have h2 := Complex.abs_re_le_norm ((m : ℂ) + (n : ℂ) * τ)
      rw [h1] at h2
      have h3 := abs_sub_abs_le_abs_add (m : ℝ) ((n : ℝ) * τ.re)
      rw [abs_mul] at h3
      linarith
    have hre2 : |(m : ℝ)| ≤ (1 + |τ.re| / τ.im) * ‖(m : ℂ) + (n : ℂ) * τ‖ := by
      have hn_le : |(n : ℝ)| ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ / τ.im := (le_div_iff₀ hτ).mpr him
      calc |(m : ℝ)| ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ + |(n : ℝ)| * |τ.re| := hre
        _ ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ + (‖(m : ℂ) + (n : ℂ) * τ‖ / τ.im) * |τ.re| := by gcongr
        _ = (1 + |τ.re| / τ.im) * ‖(m : ℂ) + (n : ℂ) * τ‖ := by ring
    have hc1 : c ≤ τ.im / 2 := min_le_left _ _
    have hc2 : c * (1 + |τ.re| / τ.im) ≤ 1 / 2 := by
      have hle : c ≤ τ.im / (2 * (τ.im + |τ.re|)) := min_le_right _ _
      have h1 : 1 + |τ.re| / τ.im = (τ.im + |τ.re|) / τ.im := by field_simp
      rw [h1]
      calc c * ((τ.im + |τ.re|) / τ.im)
          ≤ (τ.im / (2 * (τ.im + |τ.re|))) * ((τ.im + |τ.re|) / τ.im) := by gcongr
        _ = 1 / 2 := by
            have : τ.im + |τ.re| ≠ 0 := by linarith [abs_nonneg τ.re]
            field_simp
    have h_m : c * |(m : ℝ)| ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ / 2 := by
      calc c * |(m : ℝ)| ≤ c * ((1 + |τ.re| / τ.im) * ‖(m : ℂ) + (n : ℂ) * τ‖) := by gcongr
        _ = (c * (1 + |τ.re| / τ.im)) * ‖(m : ℂ) + (n : ℂ) * τ‖ := by ring
        _ ≤ (1 / 2) * ‖(m : ℂ) + (n : ℂ) * τ‖ := by gcongr
        _ = ‖(m : ℂ) + (n : ℂ) * τ‖ / 2 := by ring
    have h_n : c * |(n : ℝ)| ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ / 2 := by
      calc c * |(n : ℝ)| ≤ (τ.im / 2) * |(n : ℝ)| := by gcongr
        _ = (|(n : ℝ)| * τ.im) / 2 := by ring
        _ ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ / 2 := by gcongr
    have hm_cast : (|m| : ℝ) = |(m : ℝ)| := by simp
    have hn_cast : (|n| : ℝ) = |(n : ℝ)| := by simp
    rw [hm_cast, hn_cast]
    linarith
  have h1d : Summable (fun k : ℤ => (max (|k| : ℝ) 1) ^ (-(s.re / 2))) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine Summable.of_nat_of_neg ?_ ?_
    · refine Summable.of_norm_bounded_eventually_nat hnat ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (by positivity), Int.cast_natCast,
        abs_of_nonneg (by positivity), max_eq_left hn1, Real.rpow_neg (by positivity)]
    · refine Summable.of_norm_bounded_eventually_nat hnat ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (by positivity), Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (by positivity), max_eq_left hn1, Real.rpow_neg (by positivity)]
  have h2d : Summable (fun p : ℤ × ℤ =>
      (max (|p.1| : ℝ) 1) ^ (-(s.re / 2)) * (max (|p.2| : ℝ) 1) ^ (-(s.re / 2))) :=
    h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  set C : ℝ := Real.exp (|s.im| * π) * (c / 2) ^ (-s.re) with hC_def
  refine Summable.of_norm_bounded_eventually (h2d.mul_left C) ?_
  rw [Filter.eventually_cofinite]
  set B : ℝ := max (4 * ‖z‖ / c) 2 with hB_def
  have hfin : {p : ℤ × ℤ | (|p.1| : ℝ) + (|p.2| : ℝ) ≤ B}.Finite := by
    have hsub : {p : ℤ × ℤ | (|p.1| : ℝ) + (|p.2| : ℝ) ≤ B} ⊆
        (Set.Icc (-⌈B⌉) (⌈B⌉)) ×ˢ (Set.Icc (-⌈B⌉) (⌈B⌉)) := by
      intro ⟨m, n⟩ hmn
      simp only [mem_setOf_eq] at hmn
      have hm1 : (|m| : ℝ) ≤ (⌈B⌉ : ℤ) := le_trans (by linarith [show (0 : ℝ) ≤ (|n| : ℝ) by positivity]) (Int.le_ceil B)
      have hn1 : (|n| : ℝ) ≤ (⌈B⌉ : ℤ) := le_trans (by linarith [show (0 : ℝ) ≤ (|m| : ℝ) by positivity]) (Int.le_ceil B)
      exact ⟨abs_le.mp (by exact_mod_cast hm1), abs_le.mp (by exact_mod_cast hn1)⟩
    exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub
  refine hfin.subset ?_
  intro ⟨m, n⟩ hmn
  simp only [mem_setOf_eq, not_le] at hmn ⊢
  by_contra hlt
  push_neg at hlt
  have hsum_ge : 4 * ‖z‖ / c < (|m| : ℝ) + (|n| : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlt
  have hsum_ge2 : 2 < (|m| : ℝ) + (|n| : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlt
  have hlat_ge : 2 * ‖z‖ ≤ ‖(m : ℂ) + (n : ℂ) * τ‖ := by
    have h1 := hlattice m n
    have h2 : 4 * ‖z‖ < c * ((|m| : ℝ) + (|n| : ℝ)) := by
      rw [div_lt_iff₀ hc_pos] at hsum_ge
      linarith
    linarith [norm_nonneg z]
  have hnorm_ge : (c / 2) * ((|m| : ℝ) + (|n| : ℝ)) ≤ ‖z + m + n * τ‖ := by
    have h1 : ‖(m : ℂ) + (n : ℂ) * τ‖ - ‖z‖ ≤ ‖z + (m : ℂ) + (n : ℂ) * τ‖ := by
      have := norm_sub_norm_le ((m : ℂ) + (n : ℂ) * τ) (-z)
      simpa [sub_neg_eq_add, add_assoc, add_comm, add_left_comm] using this
    have h2 := hlattice m n
    linarith
  have hamgm : (max (|m| : ℝ) 1) * (max (|n| : ℝ) 1) ≤ ((|m| : ℝ) + (|n| : ℝ)) ^ 2 := by
    have h1 : max (|m| : ℝ) 1 ≤ (|m| : ℝ) + (|n| : ℝ) := by
      refine max_le ?_ (by linarith)
      linarith [show (0 : ℝ) ≤ (|n| : ℝ) by positivity]
    have h2 : max (|n| : ℝ) 1 ≤ (|m| : ℝ) + (|n| : ℝ) := by
      refine max_le ?_ (by linarith)
      linarith [show (0 : ℝ) ≤ (|m| : ℝ) by positivity]
    rw [sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow_le : ‖z + m + n * τ‖ ^ (-s.re) ≤
      (c / 2) ^ (-s.re) * ((max (|m| : ℝ) 1) ^ (-(s.re / 2)) * (max (|n| : ℝ) 1) ^ (-(s.re / 2))) := by
    have hsum_pos : 0 < (|m| : ℝ) + (|n| : ℝ) := by linarith
    have h1 : ‖z + m + n * τ‖ ^ (-s.re) ≤ ((c / 2) * ((|m| : ℝ) + (|n| : ℝ))) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by linarith)
    rw [Real.mul_rpow (by positivity) hsum_pos.le] at h1
    refine h1.trans ?_
    gcongr
    have h2 : (((|m| : ℝ) + (|n| : ℝ)) ^ 2) ^ (-(s.re / 2)) ≤
        ((max (|m| : ℝ) 1) * (max (|n| : ℝ) 1)) ^ (-(s.re / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hamgm (by linarith)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_pos.le,
      Real.mul_rpow (by positivity) (by positivity)] at h2
    have h3 : (2 : ℝ) * -(s.re / 2) = -s.re := by ring
    simpa [h3] using h2
  have hfinal : ‖1 / (z + m + n * τ) ^ s‖ ≤
      C * ((max (|m| : ℝ) 1) ^ (-(s.re / 2)) * (max (|n| : ℝ) 1) ^ (-(s.re / 2))) := by
    refine (norm_one_div_cpow_le (hz_ne (m, n))).trans ?_
    rw [hC_def, mul_assoc]
    gcongr
  linarith

noncomputable def upperSum (τ ζ s : ℂ) : ℂ :=
  (2 * π * (-I) ^ s / Complex.Gamma s) *
    ∑' k : ℕ, ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) *
      cexp (2 * π * I * ζ * (k + 1 : ℕ)) / (1 - cexp (2 * π * I * τ * (k + 1 : ℕ)))

lemma differentiable_upperSum {τ ζ : ℂ} (hτ : 0 < τ.im) (hζ : 0 < ζ.im) :
    Differentiable ℂ (upperSum τ ζ) := by
  have hpre : Differentiable ℂ (fun s : ℂ => 2 * π * (-I) ^ s / Complex.Gamma s) := by
    have h1 : Differentiable ℂ (fun s : ℂ => 2 * (π : ℂ) * (-I) ^ s) :=
      (differentiable_const _).mul (differentiable_id.const_cpow (Or.inl (neg_ne_zero.mpr I_ne_zero)))
    have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
      simpa only [one_div] using Complex.differentiable_one_div_Gamma
    have heq : (fun s : ℂ => 2 * π * (-I) ^ s / Complex.Gamma s) =
        (fun s : ℂ => 2 * (π : ℂ) * (-I) ^ s) * (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
      ext s; simp [div_eq_mul_inv]
    rw [heq]
    exact h1.mul h2
  refine hpre.mul (fun s₀ => ?_)
  let U : Set ℂ := Metric.ball s₀ 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  set M : ℝ := |s₀.re| + 2 with hM_def
  set δ : ℝ := 1 - Real.exp (-2 * π * τ.im) with hδ_def
  have hδ_pos : 0 < δ := by
    have : Real.exp (-2 * π * τ.im) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])
    linarith
  have hdom : Summable (fun k : ℕ =>
      ((2 * π) ^ M / δ) * (((k + 1 : ℕ) : ℝ) ^ M * Real.exp (-(2 * π * ζ.im) * (k + 1 : ℕ)))) :=
    (summable_rpow_mul_exp_neg_nat (p := M) (c := 2 * π * ζ.im) (by positivity)).mul_left _
  have hdiff_on : DifferentiableOn ℂ (fun s : ℂ =>
      ∑' k : ℕ, ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) *
        cexp (2 * π * I * ζ * (k + 1 : ℕ)) / (1 - cexp (2 * π * I * τ * (k + 1 : ℕ)))) U := by
    refine differentiableOn_tsum_of_summable_norm hdom (fun k => ?_) hU_open (fun k s hs => ?_)
    · refine Differentiable.differentiableOn ?_
      have hbase : ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      exact (((differentiable_id.sub_const 1).const_cpow (Or.inl hbase)).mul_const _).div_const _
    · have hs_re : s.re - 1 ≤ M := by
        rw [Metric.mem_ball, Complex.dist_eq] at hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have h1 := (abs_lt.mp (lt_of_le_of_lt hre hs)).2
        have h2 := le_abs_self s₀.re
        linarith [hM_def]
      have hdenom : δ ≤ ‖1 - cexp (2 * π * I * τ * (k + 1 : ℕ))‖ := by
        have h1 : 1 - ‖cexp (2 * π * I * τ * (k + 1 : ℕ))‖ ≤
            ‖1 - cexp (2 * π * I * τ * (k + 1 : ℕ))‖ := by
          simpa using norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * τ * (k + 1 : ℕ)))
        have h2 : ‖cexp (2 * π * I * τ * (k + 1 : ℕ))‖ = Real.exp (-2 * π * τ.im * (k + 1 : ℕ)) := by
          rw [Complex.norm_exp]
          congr 1
          simp [Complex.mul_re, Complex.mul_im]
        have h3 : Real.exp (-2 * π * τ.im * (k + 1 : ℕ)) ≤ Real.exp (-2 * π * τ.im) := by
          refine Real.exp_le_exp.mpr ?_
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
          have hpos : 0 < 2 * π * τ.im := by positivity
          nlinarith
        linarith [hδ_def]
      have hnum : ‖((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) *
          cexp (2 * π * I * ζ * (k + 1 : ℕ))‖ ≤
          (2 * π) ^ M * ((k + 1 : ℕ) : ℝ) ^ M * Real.exp (-(2 * π * ζ.im) * (k + 1 : ℕ)) := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_exp]
        have hre_exp : (2 * (π : ℂ) * I * ζ * ((k + 1 : ℕ) : ℂ)).re =
            -(2 * π * ζ.im) * ((k + 1 : ℕ) : ℝ) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre_exp]
        simp only [Complex.sub_re, Complex.one_re]
        have hbase_ge : 1 ≤ 2 * π * ((k + 1 : ℕ) : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
          nlinarith [Real.pi_gt_three]
        have hrpow : (2 * π * ((k + 1 : ℕ) : ℝ)) ^ (s.re - 1) ≤
            (2 * π) ^ M * ((k + 1 : ℕ) : ℝ) ^ M := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hbase_ge hs_re
        gcongr
      rw [norm_div]
      calc ‖((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * ζ * (k + 1 : ℕ))‖ /
            ‖1 - cexp (2 * π * I * τ * (k + 1 : ℕ))‖
          ≤ ((2 * π) ^ M * ((k + 1 : ℕ) : ℝ) ^ M * Real.exp (-(2 * π * ζ.im) * (k + 1 : ℕ))) / δ := by
            gcongr
        _ = (2 * π) ^ M / δ * (((k + 1 : ℕ) : ℝ) ^ M * Real.exp (-(2 * π * ζ.im) * (k + 1 : ℕ))) := by
            ring
  exact hdiff_on.differentiableAt (Metric.ball_mem_nhds s₀ zero_lt_one)

set_option maxHeartbeats 800000 in
lemma upperSum_eq_tsum {τ ζ s : ℂ} (hτ : 0 < τ.im) (hζ : 0 < ζ.im) (hs : 2 < s.re) :
    upperSum τ ζ s = ∑' j : ℕ, ∑' m : ℤ, 1 / (ζ + m + j * τ) ^ s := by
  have hrow : ∀ j : ℕ, ∑' m : ℤ, 1 / (ζ + m + j * τ) ^ s =
      (2 * π * (-I) ^ s / Complex.Gamma s) *
        ∑' k : ℕ, ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) *
          cexp (2 * π * I * (ζ + j * τ) * (k + 1 : ℕ)) := by
    intro j
    have hj : 0 < (ζ + j * τ).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, add_zero]
      have : (0 : ℝ) ≤ (j : ℝ) * τ.im := by positivity
      linarith
    have h1 := lipschitz_summation hj hs
    refine (tsum_congr (fun m => ?_)).trans h1
    congr 2
    ring
  simp_rw [hrow, tsum_mul_left]
  rw [upperSum]
  congr 1
  let f : ℕ × ℕ → ℂ := fun p =>
    ((2 * π * (p.2 + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * (ζ + p.1 * τ) * (p.2 + 1 : ℕ))
  have hf_sum : Summable f := by
    have h1 : Summable (fun j : ℕ => Real.exp (-2 * π * τ.im * (j : ℝ))) := by
      have hr : Real.exp (-2 * π * τ.im) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])
      have hg := summable_geometric_of_lt_one (Real.exp_pos _).le hr
      refine hg.congr (fun j => ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Summable (fun k : ℕ =>
        (2 * π) ^ (s.re - 1) * (((k + 1 : ℕ) : ℝ) ^ (s.re - 1) * Real.exp (-(2 * π * ζ.im) * (k + 1 : ℕ)))) :=
      (summable_rpow_mul_exp_neg_nat (p := s.re - 1) (c := 2 * π * ζ.im) (by positivity)).mul_left _
    have hprod := h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded hprod (fun ⟨j, k⟩ => ?_)
    show ‖f (j, k)‖ ≤ _
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_exp,
      Complex.sub_re, Complex.one_re, Real.mul_rpow (by positivity) (by positivity)]
    have hre : (2 * (π : ℂ) * I * (ζ + (j : ℂ) * τ) * ((k + 1 : ℕ) : ℂ)).re =
        -(2 * π * ζ.im) * ((k + 1 : ℕ) : ℝ) + -2 * π * τ.im * (j : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [hre, Real.exp_add]
    have hexp_le : Real.exp (-2 * π * τ.im * (j : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
        Real.exp (-2 * π * τ.im * (j : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hpos : 0 ≤ 2 * π * τ.im * (j : ℝ) := by positivity
      nlinarith
    calc (2 * π) ^ (s.re - 1) * ((k + 1 : ℕ) : ℝ) ^ (s.re - 1) *
          (Real.exp (-(2 * π * ζ.im) * ((k + 1 : ℕ) : ℝ)) *
            Real.exp (-2 * π * τ.im * (j : ℝ) * ((k + 1 : ℕ) : ℝ)))
        ≤ (2 * π) ^ (s.re - 1) * ((k + 1 : ℕ) : ℝ) ^ (s.re - 1) *
          (Real.exp (-(2 * π * ζ.im) * ((k + 1 : ℕ) : ℝ)) *
            Real.exp (-2 * π * τ.im * (j : ℝ))) := by gcongr
      _ = Real.exp (-2 * π * τ.im * (j : ℝ)) *
          ((2 * π) ^ (s.re - 1) * (((k + 1 : ℕ) : ℝ) ^ (s.re - 1) *
            Real.exp (-(2 * π * ζ.im) * ((k + 1 : ℕ) : ℝ)))) := by ring
  have hswap : ∑' j : ℕ, ∑' k : ℕ, f (j, k) = ∑' k : ℕ, ∑' j : ℕ, f (j, k) :=
    (Summable.tsum_comm' (f := fun j k => f (j, k)) hf_sum (fun j => hf_sum.prod_factor j)
      (fun k => hf_sum.comp_injective (i := fun j : ℕ => (j, k)) (fun a b h => (Prod.mk.inj h).1))).symm
  rw [hswap]
  refine tsum_congr (fun k => ?_)
  have hq : ‖cexp (2 * π * I * τ * (k + 1 : ℕ))‖ < 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_lt_one_iff.mpr ?_
    have hre : (2 * (π : ℂ) * I * τ * ((k + 1 : ℕ) : ℂ)).re =
        -2 * π * τ.im * ((k + 1 : ℕ) : ℝ) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hpos : 0 < 2 * π * τ.im := by positivity
    nlinarith
  have hterm : ∀ j : ℕ, f (j, k) =
      (((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * ζ * (k + 1 : ℕ))) *
        (cexp (2 * π * I * τ * (k + 1 : ℕ))) ^ j := by
    intro j
    simp only [f]
    rw [← Complex.exp_nat_mul]
    calc ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * (ζ + j * τ) * (k + 1 : ℕ))
        = ((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) *
            (cexp (2 * π * I * ζ * (k + 1 : ℕ)) * cexp ((j : ℂ) * (2 * π * I * τ * (k + 1 : ℕ)))) := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = (((2 * π * (k + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1) * cexp (2 * π * I * ζ * (k + 1 : ℕ))) *
            cexp ((j : ℂ) * (2 * π * I * τ * (k + 1 : ℕ))) := by ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq, div_eq_mul_inv]

lemma meromorphicOn_hurwitzZeta (a : UnitAddCircle) :
    MeromorphicOn (HurwitzZeta.hurwitzZeta a) Set.univ := by
  have hinvG : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) := by
    have heq : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) =
        fun s : ℂ => (π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
      ext s
      rw [Complex.Gammaℝ_def, mul_inv, neg_div, Complex.cpow_neg, inv_inv]
    rw [heq]
    have h1 : Differentiable ℂ (fun s : ℂ => (π : ℂ) ^ (s / 2)) :=
      (differentiable_id.div_const 2).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) := by
      have hG : Differentiable ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
        simpa only [one_div] using Complex.differentiable_one_div_Gamma
      exact hG.comp (differentiable_id.div_const 2)
    exact h1.mul h2
  have hentire : Differentiable ℂ (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s) := by
    intro s
    by_cases hs : s = 1
    · subst hs
      exact HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div a
    · have h1 : DifferentiableAt ℂ (HurwitzZeta.hurwitzZeta a) s :=
        HurwitzZeta.differentiableAt_hurwitzZeta a hs
      have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1) / Complex.Gammaℝ w) s := by
        have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
        have ha1 : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) s :=
          (differentiableAt_const 1).div (differentiableAt_id.sub_const 1) hsub
        have h2_eq : (fun w : ℂ => 1 / (w - 1) / Complex.Gammaℝ w) =
            (fun w : ℂ => 1 / (w - 1)) * (fun w : ℂ => (Complex.Gammaℝ w)⁻¹) := by
          ext w; simp [div_eq_mul_inv]
        rw [h2_eq]
        exact ha1.mul (hinvG s)
      exact h1.sub h2
  have hM1 : MeromorphicOn (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s) Set.univ :=
    (analyticOnNhd_univ_iff_differentiable.mpr hentire).meromorphicOn
  have hM2 : MeromorphicOn (fun s : ℂ => 1 / (s - 1) / Complex.Gammaℝ s) Set.univ := by
    have h1 : MeromorphicOn (fun s : ℂ => (1 : ℂ) / (s - 1)) Set.univ :=
      (MeromorphicOn.const 1).div (MeromorphicOn.id.sub (MeromorphicOn.const 1))
    have h2 : MeromorphicOn (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) Set.univ :=
      (analyticOnNhd_univ_iff_differentiable.mpr hinvG).meromorphicOn
    have h2_eq : (fun s : ℂ => 1 / (s - 1) / Complex.Gammaℝ s) =
        (fun s : ℂ => (1 : ℂ) / (s - 1)) * (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) := by
      ext s; simp [div_eq_mul_inv]
    rw [h2_eq]
    exact h1.mul h2
  have hsum := hM1.add hM2
  refine hsum.congr (fun s _ => ?_) isOpen_univ
  simp only [Pi.add_apply]
  ring

lemma tsum_int_eq_add_nat {f : ℤ → ℂ} (hf : Summable f) :
    ∑' m : ℤ, f m = (∑' k : ℕ, f (k : ℤ)) + (∑' k : ℕ, f (-(k + 1 : ℕ) : ℤ)) := by
  rw [← tsum_nat_add_neg_add_one hf]
  have h1 : Summable (fun k : ℕ => f (k : ℤ)) := hf.comp_injective Int.ofNat_injective
  have h2 : Summable (fun k : ℕ => f (-(k + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  rw [← h1.tsum_add h2]
  refine tsum_congr (fun k => ?_)
  push_cast
  rfl

end OMA.P_mo_164427

theorem OMA.solution : type_of% @OMA.S_mo_164427.main := by
  intro τ z hτ hz
  open OMA.P_mo_164427 Complex Real Filter Topology Set in
  set n₀ : ℤ := ⌊-z.im / τ.im⌋ + 1 with hn₀_def
  set n₁ : ℤ := ⌈-z.im / τ.im⌉ - 1 with hn₁_def
  have hζ_pos : 0 < (z + n₀ * τ).im := by
    have hlt : -z.im / τ.im < (n₀ : ℝ) := by
      rw [hn₀_def]; push_cast; exact Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hτ).mp hlt
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero]
    linarith
  have hζ_neg : 0 < (-(z + n₁ * τ)).im := by
    have hlt : (n₁ : ℝ) < -z.im / τ.im := by
      rw [hn₁_def]; push_cast; linarith [Int.ceil_lt_add_one (-z.im / τ.im)]
    have hmul := (lt_div_iff₀ hτ).mp hlt
    simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero]
    linarith
  let F_up : ℂ → ℂ := upperSum τ (z + n₀ * τ)
  let F_down : ℂ → ℂ := fun s => cexp (I * π * s) * upperSum τ (-(z + n₁ * τ)) s
  have hF_up_mero : MeromorphicOn F_up Set.univ :=
    (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_upperSum hτ hζ_pos)).meromorphicOn
  have hF_down_mero : MeromorphicOn F_down Set.univ := by
    have hd : Differentiable ℂ F_down :=
      ((differentiable_id.const_mul (I * π)).cexp).mul (differentiable_upperSum hτ hζ_neg)
    exact (analyticOnNhd_univ_iff_differentiable.mpr hd).meromorphicOn
  have hup_eq : ∀ s : ℂ, 2 < s.re →
      F_up s = ∑' j : ℕ, ∑' m : ℤ, 1 / (z + m + (n₀ + j : ℤ) * τ) ^ s := by
    intro s hs
    dsimp only [F_up]
    rw [upperSum_eq_tsum hτ hζ_pos hs]
    refine tsum_congr (fun j => tsum_congr (fun m => ?_))
    congr 2
    push_cast
    ring
  have hdown_eq : ∀ s : ℂ, 2 < s.re →
      F_down s = ∑' j : ℕ, ∑' m : ℤ, 1 / (z + m + (n₁ - j : ℤ) * τ) ^ s := by
    intro s hs
    change cexp (I * π * s) * upperSum τ (-(z + n₁ * τ)) s = _
    rw [upperSum_eq_tsum hτ hζ_neg hs, ← tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [← tsum_mul_left, ← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr (fun m => ?_)
    have hw_neg : (z + m + (n₁ - j : ℤ) * τ).im < 0 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero, Complex.neg_im] at hζ_neg ⊢
      have hj : (0 : ℝ) ≤ (j : ℝ) * τ.im := by positivity
      push_cast
      linarith
    rw [cpow_of_im_neg hw_neg s]
    simp only [Equiv.neg_apply]
    congr 3
    push_cast
    ring
  by_cases hmid : ∃ n₂ : ℤ, (z + n₂ * τ).im = 0
  · obtain ⟨n₂, hn₂⟩ := hmid
    have hn₂_eq : -z.im / τ.im = (n₂ : ℝ) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero] at hn₂
      rw [div_eq_iff hτ.ne']
      linarith
    have hn₀_val : n₀ = n₂ + 1 := by
      rw [hn₀_def, hn₂_eq, Int.floor_intCast]
    have hn₁_val : n₁ = n₂ - 1 := by
      rw [hn₁_def, hn₂_eq, Int.ceil_intCast]
    set x : ℝ := (z + n₂ * τ).re with hx_def
    have hzx : z + n₂ * τ = (x : ℂ) := Complex.ext rfl (by simpa using hn₂)
    set a : ℝ := Int.fract x with ha_def
    have ha_nonneg : 0 ≤ a := Int.fract_nonneg x
    have ha_lt_one : a < 1 := Int.fract_lt_one x
    have ha_pos : 0 < a := by
      refine ha_nonneg.lt_of_ne' (fun h => ?_)
      rw [ha_def, Int.fract_eq_zero_iff] at h
      obtain ⟨k, hk⟩ := h
      apply hz k (-n₂)
      have : z + n₂ * τ = (k : ℂ) := by rw [hzx, ← hk]; push_cast; rfl
      push_cast
      linear_combination this
    let F_mid : ℂ → ℂ := fun s =>
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s +
        cexp (-I * π * s) * HurwitzZeta.hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) s
    have hF_mid_mero : MeromorphicOn F_mid Set.univ := by
      have h1 := meromorphicOn_hurwitzZeta (a : UnitAddCircle)
      have h2 := meromorphicOn_hurwitzZeta ((1 - a : ℝ) : UnitAddCircle)
      have hexp : MeromorphicOn (fun s : ℂ => cexp (-I * π * s)) Set.univ :=
        (analyticOnNhd_univ_iff_differentiable.mpr
          ((differentiable_id.const_mul (-I * π)).cexp)).meromorphicOn
      exact h1.add (hexp.mul h2)
    refine ⟨fun s => F_up s + F_down s + F_mid s, (hF_up_mero.add hF_down_mero).add hF_mid_mero, ?_⟩
    intro s hs
    have hsum_prod := summable_prod_lattice hτ hz hs
    have hmid_eq : F_mid s = ∑' m : ℤ, 1 / (z + m + n₂ * τ) ^ s := by
      have hreidx : ∑' m : ℤ, 1 / (z + m + n₂ * τ) ^ s = ∑' m : ℤ, 1 / ((a : ℂ) + m) ^ s := by
        rw [← Equiv.tsum_eq (Equiv.addRight (-⌊x⌋))]
        refine tsum_congr (fun m => ?_)
        congr 2
        change z + ((m + -⌊x⌋ : ℤ) : ℂ) + n₂ * τ = (a : ℂ) + m
        have h1 : z + ((m + -⌊x⌋ : ℤ) : ℂ) + n₂ * τ = (z + n₂ * τ) + ((m + -⌊x⌋ : ℤ) : ℂ) := by ring
        rw [h1, hzx]
        have hfract : (a : ℂ) = (x : ℂ) - (⌊x⌋ : ℂ) := by
          rw [ha_def, Int.fract]; push_cast; ring
        rw [hfract]
        push_cast
        ring
      rw [hreidx]
      have ha_ne : ∀ m : ℤ, (a : ℂ) + m ≠ 0 := by
        intro m hm
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.ofReal_re, Complex.intCast_re, Complex.zero_re] at hre
        have hm_eq : (m : ℝ) = -a := by linarith
        have : -1 < (m : ℝ) ∧ (m : ℝ) < 0 := ⟨by linarith, by linarith⟩
        have hm1 : (-1 : ℤ) < m := by exact_mod_cast this.1
        have hm2 : m < (0 : ℤ) := by exact_mod_cast this.2
        omega
      have hsum_a := summable_int_one_div_cpow ha_ne (by linarith)
      rw [tsum_int_eq_add_nat hsum_a]
      have hpos_sum : ∑' k : ℕ, 1 / ((a : ℂ) + ((k : ℤ) : ℂ)) ^ s =
          HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
        have hH := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := a) ⟨ha_nonneg, ha_lt_one.le⟩
          (by linarith)
        rw [← hH.tsum_eq]
        refine tsum_congr (fun k => ?_)
        push_cast
        rw [add_comm]
      have hneg_sum : ∑' k : ℕ, 1 / ((a : ℂ) + ((-(k + 1 : ℕ) : ℤ) : ℂ)) ^ s =
          cexp (-I * π * s) * HurwitzZeta.hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) s := by
        have hH := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 1 - a)
          ⟨by linarith, by linarith⟩ (by linarith)
        rw [← hH.tsum_eq, ← tsum_mul_left]
        refine tsum_congr (fun k => ?_)
        have hr_pos : 0 < (k : ℝ) + (1 - a) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have heq : (a : ℂ) + ((-(k + 1 : ℕ) : ℤ) : ℂ) = -(((k : ℝ) + (1 - a) : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq, cpow_neg_ofReal_pos hr_pos s]
        push_cast
        rfl
      rw [hpos_sum, hneg_sum]
    dsimp only
    rw [hup_eq s hs, hdown_eq s hs, hmid_eq]
    have hsum_swap : Summable (fun p : ℤ × ℤ => 1 / (z + p.2 + p.1 * τ) ^ s) :=
      hsum_prod.comp_injective (i := fun p : ℤ × ℤ => (p.2, p.1)) (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        have := Prod.mk.inj h
        exact Prod.ext this.2 this.1)
    have hprod_eq : ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s =
        ∑' n : ℤ, ∑' m : ℤ, 1 / (z + m + n * τ) ^ s := by
      have h1 : ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s =
          ∑' p : ℤ × ℤ, 1 / (z + p.2 + p.1 * τ) ^ s := by
        rw [← Equiv.tsum_eq (Equiv.prodComm ℤ ℤ)]
        rfl
      rw [h1]
      exact hsum_swap.tsum_prod' hsum_swap.prod_factor
    rw [hprod_eq]
    have hsum_n : Summable (fun n : ℤ => ∑' m : ℤ, 1 / (z + m + n * τ) ^ s) :=
      (hsum_swap.hasSum.prod_fiberwise fun n => (hsum_swap.prod_factor n).hasSum).summable
    have hshift : ∑' n : ℤ, ∑' m : ℤ, 1 / (z + m + n * τ) ^ s =
        ∑' n : ℤ, ∑' m : ℤ, 1 / (z + m + (n₂ + n : ℤ) * τ) ^ s := by
      rw [← Equiv.tsum_eq (Equiv.addLeft n₂)]
      rfl
    rw [hshift]
    have hsum_n' : Summable (fun n : ℤ => ∑' m : ℤ, 1 / (z + m + (n₂ + n : ℤ) * τ) ^ s) :=
      hsum_n.comp_injective (add_right_injective n₂)
    rw [tsum_int_eq_add_nat hsum_n']
    have hnat_sum : Summable (fun k : ℕ => ∑' m : ℤ, 1 / (z + m + (n₂ + (k : ℤ) : ℤ) * τ) ^ s) :=
      hsum_n'.comp_injective Int.ofNat_injective
    rw [hnat_sum.tsum_eq_zero_add]
    have hup_match : (∑' j : ℕ, ∑' m : ℤ, 1 / (z + m + (n₀ + j : ℤ) * τ) ^ s) =
        ∑' j : ℕ, ∑' m : ℤ, 1 / (z + m + (n₂ + ((j + 1 : ℕ) : ℤ) : ℤ) * τ) ^ s := by
      refine tsum_congr (fun j => tsum_congr (fun m => ?_))
      rw [hn₀_val]
      congr 2
      push_cast
      ring
    have hdown_match : (∑' j : ℕ, ∑' m : ℤ, 1 / (z + m + (n₁ - j : ℤ) * τ) ^ s) =
        ∑' j : ℕ, ∑' m : ℤ, 1 / (z + m + (n₂ + (-(j + 1 : ℕ) : ℤ) : ℤ) * τ) ^ s := by
      refine tsum_congr (fun j => tsum_congr (fun m => ?_))
      rw [hn₁_val]
      congr 2
      push_cast
      ring
    have hzero_match : (∑' m : ℤ, 1 / (z + m + (n₂ + ((0 : ℕ) : ℤ) : ℤ) * τ) ^ s) =
        ∑' m : ℤ, 1 / (z + m + n₂ * τ) ^ s := by
      simp
    rw [hup_match, hdown_match, hzero_match]
    ring
  · push_neg at hmid
    have hnot_int : ∀ k : ℤ, -z.im / τ.im ≠ (k : ℝ) := by
      intro k hk
      apply hmid k
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero]
      have := (div_eq_iff hτ.ne').mp hk
      linarith
    have hn₀_n₁ : n₀ = n₁ + 1 := by
      have hceil : ⌈-z.im / τ.im⌉ = ⌊-z.im / τ.im⌋ + 1 := by
        have h1 : (⌊-z.im / τ.im⌋ : ℝ) < -z.im / τ.im :=
          (Int.floor_le _).lt_of_ne (Ne.symm (hnot_int _))
        have h2 : -z.im / τ.im < (⌊-z.im / τ.im⌋ + 1 : ℤ) := by
          push_cast; exact Int.lt_floor_add_one _
        exact Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, h2.le⟩
      rw [hn₀_def, hn₁_def, hceil]
      omega
    refine ⟨fun s => F_up s + F_down s, hF_up_mero.add hF_down_mero, ?_⟩
    intro s hs
    have hsum_prod := summable_prod_lattice hτ hz hs
    dsimp only
    rw [hup_eq s hs, hdown_eq s hs]
    have hsum_swap : Summable (fun p : ℤ × ℤ => 1 / (z + p.2 + p.1 * τ) ^ s) :=
      hsum_prod.comp_injective (i := fun p : ℤ × ℤ => (p.2, p.1)) (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        have := Prod.mk.inj h
        exact Prod.ext this.2 this.1)
    have hprod_eq : ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s =
        ∑' n : ℤ, ∑' m : ℤ, 1 / (z + m + n * τ) ^ s := by
      have h1 : ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s =
          ∑' p : ℤ × ℤ, 1 / (z + p.2 + p.1 * τ) ^ s := by
        rw [← Equiv.tsum_eq (Equiv.prodComm ℤ ℤ)]
        rfl
      rw [h1]
      exact hsum_swap.tsum_prod' hsum_swap.prod_factor
    rw [hprod_eq]
    have hsum_n : Summable (fun n : ℤ => ∑' m : ℤ, 1 / (z + m + n * τ) ^ s) :=
      (hsum_swap.hasSum.prod_fiberwise fun n => (hsum_swap.prod_factor n).hasSum).summable
    have hshift : ∑' n : ℤ, ∑' m : ℤ, 1 / (z + m + n * τ) ^ s =
        ∑' n : ℤ, ∑' m : ℤ, 1 / (z + m + (n₀ + n : ℤ) * τ) ^ s := by
      rw [← Equiv.tsum_eq (Equiv.addLeft n₀)]
      rfl
    rw [hshift]
    have hsum_n' : Summable (fun n : ℤ => ∑' m : ℤ, 1 / (z + m + (n₀ + n : ℤ) * τ) ^ s) :=
      hsum_n.comp_injective (add_right_injective n₀)
    rw [tsum_int_eq_add_nat hsum_n']
    congr 1
    refine tsum_congr (fun j => tsum_congr (fun m => ?_))
    rw [hn₀_n₁]
    congr 2
    push_cast
    ring
