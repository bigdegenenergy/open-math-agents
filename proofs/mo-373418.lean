import OMAStatements.S_mo_373418

open MeasureTheory Set Filter Complex
open scoped ENNReal Topology Real
open OMA.S_mo_373418

namespace OMA.P_mo_373418

private lemma isOpen_Ω : IsOpen Ω := by
  have h1 : IsOpen {p : ℂ × ℂ | ‖p.1‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {p : ℂ × ℂ | ‖p.2 + p.1‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_snd.add continuous_fst)) continuous_const
  exact h1.inter h2

private lemma lowerRadius_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ lowerRadius n := by
  unfold lowerRadius
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma lowerRadius_pos (n : ℕ) : 0 < lowerRadius n := by
  linarith [lowerRadius_ge_half n]

private lemma upperRadius_sub_lowerRadius (n : ℕ) :
    upperRadius n - lowerRadius n = 1 / (4 * ((n : ℝ) + 1)) := by
  unfold upperRadius lowerRadius
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h]
  ring

private lemma lowerRadius_lt_upperRadius (n : ℕ) : lowerRadius n < upperRadius n := by
  have h := upperRadius_sub_lowerRadius n
  have hpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
  linarith

private lemma upperRadius_lt_one (n : ℕ) : upperRadius n < 1 := by
  unfold upperRadius
  have hpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
  linarith

private lemma lowerRadius_pow_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ (lowerRadius n) ^ n := by
  have ha : (-2 : ℝ) ≤ -(1 / (2 * ((n : ℝ) + 1))) := by
    have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hb := one_add_mul_le_pow ha n
  have hlr : lowerRadius n = 1 + -(1 / (2 * ((n : ℝ) + 1))) := by
    unfold lowerRadius; ring
  rw [hlr]
  refine le_trans ?_ hb
  have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [show (1 : ℝ) + (n : ℝ) * -(1 / (2 * ((n : ℝ) + 1))) =
      1 - (n : ℝ) / (2 * ((n : ℝ) + 1)) by ring]
  have hfrac : (n : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    linarith
  linarith

private lemma circleMap_zero_eq_polarCoord_symm (r θ : ℝ) :
    circleMap 0 r θ = Complex.polarCoord.symm (r, θ) := by
  simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]

private lemma measurable_indicator_of_extends {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    Measurable (Ω.indicator F) := by
  classical
  have hEq : Ω.indicator F = Ω.piecewise F 0 := by
    ext p
    by_cases hp : p ∈ Ω <;> simp [hp]
  rw [hEq]
  exact hF.1.continuousOn.measurable_piecewise continuous_zero.continuousOn isOpen_Ω.measurableSet

private lemma hasDerivAt_pullShear {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt (fun z => pullShear F z u) (-(((n : ℂ) + 1) * u ^ n)) 0 := by
  have hmem : ((0 : ℂ), u) ∈ Ω := by
    simp [Ω, hu]
  have hdiff : DifferentiableAt ℂ F (0, u) :=
    hF.1.differentiableAt (isOpen_Ω.mem_nhds hmem)
  have hL : HasFDerivAt F (fderiv ℂ F (0, u)) (0, u) := hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun z : ℂ => F (z, u)) (fderiv ℂ F (0, u) (1, 0)) 0 := by
    have hφ : HasDerivAt (fun z : ℂ => (z, u)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) u)
    exact hL.comp_hasDerivAt 0 hφ
  have hL1 : fderiv ℂ F (0, u) (1, 0) = 0 :=
    h1.unique (hF.2 u hu).2
  have h2 : HasDerivAt (fun w : ℂ => F (0, w)) (fderiv ℂ F (0, u) (0, 1)) u := by
    have hφ : HasDerivAt (fun w : ℂ => ((0 : ℂ), w)) ((0 : ℂ), (1 : ℂ)) u :=
      (hasDerivAt_const u (0 : ℂ)).prodMk (hasDerivAt_id u)
    exact hL.comp_hasDerivAt u hφ
  have h2' : HasDerivAt (fun w : ℂ => F (0, w)) (((n : ℂ) + 1) * u ^ n) u := by
    have hpow : HasDerivAt (fun w : ℂ => w ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * u ^ n) u := by
      simpa using hasDerivAt_pow (n + 1) u
    have hev : (fun w : ℂ => F (0, w)) =ᶠ[𝓝 u] (fun w : ℂ => w ^ (n + 1)) := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
        (by simpa [Metric.mem_ball] using hu)] with w hw
      exact (hF.2 w (by simpa [Metric.mem_ball] using hw)).1
    simpa [Nat.cast_add, Nat.cast_one] using hpow.congr_of_eventuallyEq hev
  have hL2 : fderiv ℂ F (0, u) (0, 1) = ((n : ℂ) + 1) * u ^ n :=
    h2.unique h2'
  have hψ : HasDerivAt (fun z : ℂ => (z, u - z)) (1, -1) 0 := by
    have := (hasDerivAt_id (0 : ℂ)).prodMk ((hasDerivAt_const (0 : ℂ) u).sub (hasDerivAt_id 0))
    simpa using this
  have h3 : HasDerivAt (fun z : ℂ => pullShear F z u) (fderiv ℂ F (0, u) (1, -1)) 0 := by
    have hL' : HasFDerivAt F (fderiv ℂ F (0, u)) (0, u - 0) := by simpa using hL
    exact hL'.comp_hasDerivAt 0 hψ
  have hpair : ((1 : ℂ), (-1 : ℂ)) = (1, 0) - (0, 1) := by ext <;> simp
  rw [hpair, map_sub, hL1, hL2, zero_sub] at h3
  exact h3

private lemma cauchy_bound_circle {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {u : ℂ} (hu : ‖u‖ < 1) {r : ℝ} (hr0 : 1 / 4 < r) (hr1 : r ≤ 1 / 2) :
    ENNReal.ofReal ((Real.pi / 2) * ((n : ℝ) + 1) * ‖u‖ ^ n) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖pullShear F (circleMap 0 r θ) u‖ := by
  have hrpos : 0 < r := by linarith
  let g : ℂ → ℂ := fun z => pullShear F z u
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 r) := by
    have hmap : MapsTo (fun z : ℂ => (z, u - z)) (Metric.closedBall 0 r) Ω := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      refine ⟨by linarith, ?_⟩
      simpa [sub_add_cancel] using hu
    have hψ : Differentiable ℂ (fun z : ℂ => (z, u - z)) :=
      differentiable_id.prodMk ((differentiable_const u).sub differentiable_id)
    exact hF.1.comp hψ.differentiableOn hmap
  have hcauchy := hg_diff.deriv_eq_smul_circleIntegral hrpos
  have hderiv : deriv g 0 = -(((n : ℂ) + 1) * u ^ n) :=
    (hasDerivAt_pullShear hF hu).deriv
  rw [hderiv] at hcauchy
  have hnorm_rhs : ‖(2 * Real.pi * Complex.I) • (-(((n : ℂ) + 1) * u ^ n))‖ =
      2 * Real.pi * ((n : ℝ) + 1) * ‖u‖ ^ n := by
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, norm_pow,
      Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn]
    ring
  have hnorm_le : 2 * Real.pi * ((n : ℝ) + 1) * ‖u‖ ^ n ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / r) * ‖g (circleMap 0 r θ)‖ := by
    rw [← hnorm_rhs, ← hcauchy, circleIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    refine le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_)
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, sub_zero, norm_mul, norm_mul,
      norm_mul, Complex.norm_I, mul_one, norm_div, norm_one, norm_pow,
      norm_circleMap_zero, abs_of_pos hrpos]
    field_simp [hrpos.ne']
  have hper : Function.Periodic (fun θ : ℝ => (1 / r) * ‖g (circleMap 0 r θ)‖) (2 * Real.pi) := by
    intro θ
    simp [periodic_circleMap 0 r θ]
  have hshift :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / r) * ‖g (circleMap 0 r θ)‖ =
        ∫ θ in (-Real.pi)..Real.pi, (1 / r) * ‖g (circleMap 0 r θ)‖ := by
    have h := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h
  rw [hshift, intervalIntegral.integral_const_mul] at hnorm_le
  have hmul : 2 * Real.pi * r * ((n : ℝ) + 1) * ‖u‖ ^ n ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap 0 r θ)‖ := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_le hrpos.le
    have h2 : r * ((1 / r) * ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap 0 r θ)‖) =
        ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap 0 r θ)‖ := by
      field_simp [hrpos.ne']
    rw [h2] at h1
    linarith
  have hstep : (Real.pi / 2) * ((n : ℝ) + 1) * ‖u‖ ^ n ≤
      ∫ θ in Ioc (-Real.pi) Real.pi, ‖g (circleMap 0 r θ)‖ := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine le_trans ?_ hmul
    have hnonneg : 0 ≤ ((n : ℝ) + 1) * ‖u‖ ^ n := by positivity
    have h1 : Real.pi / 2 ≤ 2 * Real.pi * r := by nlinarith [Real.pi_pos, hr0]
    have h2 := mul_le_mul_of_nonneg_right h1 hnonneg
    linarith
  have hcont : Continuous (fun θ : ℝ => ‖g (circleMap 0 r θ)‖) := by
    have hcm : Continuous (circleMap 0 r) := continuous_circleMap 0 r
    have hmaps : ∀ θ, circleMap 0 r θ ∈ Metric.closedBall 0 r := by
      intro θ
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hrpos]
    exact (hg_diff.continuousOn.comp_continuous hcm hmaps).norm
  have hint : IntegrableOn (fun θ : ℝ => ‖g (circleMap 0 r θ)‖) (Ioc (-Real.pi) Real.pi) :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hofreal : ENNReal.ofReal (∫ θ in Ioc (-Real.pi) Real.pi, ‖g (circleMap 0 r θ)‖) =
      ∫⁻ θ in Ioc (-Real.pi) Real.pi, ENNReal.ofReal ‖g (circleMap 0 r θ)‖ :=
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => norm_nonneg _)
  calc
    ENNReal.ofReal ((Real.pi / 2) * ((n : ℝ) + 1) * ‖u‖ ^ n)
        ≤ ENNReal.ofReal (∫ θ in Ioc (-Real.pi) Real.pi, ‖g (circleMap 0 r θ)‖) :=
      ENNReal.ofReal_le_ofReal hstep
    _ = ∫⁻ θ in Ioc (-Real.pi) Real.pi, ENNReal.ofReal ‖g (circleMap 0 r θ)‖ := hofreal
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖g (circleMap 0 r θ)‖ :=
      setLIntegral_congr Ioo_ae_eq_Ioc.symm

private lemma weight_lower_bound {r t v : ℝ} (hr0 : 1 / 4 < r) (hr1 : r ≤ 1 / 2)
    (ht0 : 1 / 2 ≤ t) (hv : 0 ≤ v) :
    (1 / 32 : ℝ) * v ≤ t * r * (v / (r * (1 - Real.log r)) ^ 2) := by
  have hrpos : 0 < r := by linarith
  have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hrpos.le (by linarith)
  have hlog_lo : -3 ≤ Real.log r := by
    have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log r :=
      Real.log_le_log (by positivity) hr0.le
    have h2 : Real.log (4 : ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4)
      linarith
    have h3 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    linarith
  have hden_pos : 0 < r * (1 - Real.log r) := by
    have : 1 ≤ 1 - Real.log r := by linarith
    positivity
  have hden_le : r * (1 - Real.log r) ≤ 2 := by
    have : 1 - Real.log r ≤ 4 := by linarith
    nlinarith
  have hden_sq_pos : 0 < (r * (1 - Real.log r)) ^ 2 := by positivity
  have hden_sq_le : (r * (1 - Real.log r)) ^ 2 ≤ 4 := by nlinarith
  have hdiv : v / 4 ≤ v / (r * (1 - Real.log r)) ^ 2 :=
    div_le_div_of_nonneg_left hv hden_sq_pos hden_sq_le
  have htr : (1 / 8 : ℝ) ≤ t * r := by nlinarith
  have htrv : (1 / 8 : ℝ) * (v / 4) ≤ t * r * (v / (r * (1 - Real.log r)) ^ 2) :=
    mul_le_mul htr hdiv (by positivity) (by positivity)
  linarith

private lemma polar_ball_lintegral_ge {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r in Ioc a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (circleMap 0 r θ) ≤
      ∫⁻ z in Metric.ball (0 : ℂ) 1, f z := by
  have hsub : Ioc a b ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨lt_of_lt_of_le ha hr.1.le, hθ⟩
  have hcomp : ∫⁻ z in Metric.ball (0 : ℂ) 1, f z =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← Complex.lintegral_comp_polarCoord_symm]
    rfl
  rw [hcomp]
  have hmeas_cm : Measurable (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    have hcont : Continuous (fun p : ℝ × ℝ => (0 : ℂ) + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) := by
      fun_prop
    exact hcont.measurable
  have hmeas_int : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (circleMap 0 p.1 p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp hmeas_cm)
  have hcongr : ∀ p ∈ Ioc a b ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * f (circleMap 0 p.1 p.2) =
        ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos (lt_trans ha hr.1)]
      exact lt_of_le_of_lt hr.2 hb
    rw [indicator_of_mem hmem, circleMap_zero_eq_polarCoord_symm]
  calc
    ∫⁻ r in Ioc a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (circleMap 0 r θ)
        = ∫⁻ p in Ioc a b ×ˢ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal p.1 * f (circleMap 0 p.1 p.2) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_int.aemeasurable]
    _ = ∫⁻ p in Ioc a b ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) :=
      setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) hcongr
    _ ≤ ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) :=
      lintegral_mono_set hsub

private lemma euclideanWeightedCost_eq_iterated {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    euclideanWeightedCost F =
      ∫⁻ u in Metric.ball (0 : ℂ) 1, ∫⁻ z in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal
          (‖Ω.indicator F (z, u - z)‖ ^ 2 / (‖z‖ * (1 - Real.log ‖z‖)) ^ 2) := by
  let F₀ : ℂ × ℂ → ℂ := Ω.indicator F
  have hF₀ : Measurable F₀ := measurable_indicator_of_extends hF
  let W_orig : ℂ × ℂ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (‖F₀ p‖ ^ 2 / (‖p.1‖ * (1 - Real.log ‖p.1‖)) ^ 2)
  have hW_orig : Measurable W_orig := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((hF₀.norm.pow_const 2).div ?_)
    have hnorm1 : Measurable (fun p : ℂ × ℂ => ‖p.1‖) := continuous_norm.measurable.comp measurable_fst
    exact (hnorm1.mul (measurable_const.sub (Real.measurable_log.comp hnorm1))).pow_const 2
  have h1 : euclideanWeightedCost F = ∫⁻ p, Ω.indicator W_orig p := by
    unfold euclideanWeightedCost
    rw [← lintegral_indicator isOpen_Ω.measurableSet]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ω
    · simp [W_orig, F₀, hp]
    · simp [hp]
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ (hW_orig.indicator isOpen_Ω.measurableSet).aemeasurable]
  have h2 : ∀ z : ℂ,
      ∫⁻ w, Ω.indicator W_orig (z, w) =
        (Metric.ball (0 : ℂ) 1).indicator
          (fun z => ∫⁻ u in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal (‖F₀ (z, u - z)‖ ^ 2 / (‖z‖ * (1 - Real.log ‖z‖)) ^ 2)) z := by
    intro z
    rw [← lintegral_add_right_eq_self (fun w => Ω.indicator W_orig (z, w)) (-z)]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_congr fun u => ?_
      have hsub : u + -z = u - z := sub_eq_add_neg u z |>.symm
      rw [hsub]
      by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
      · have hmem : (z, u - z) ∈ Ω := by
          rw [Metric.mem_ball, dist_zero_right] at hz hu
          exact ⟨hz, by simpa [sub_add_cancel] using hu⟩
        rw [indicator_of_mem hmem, indicator_of_mem hu]
      · have hnot : (z, u - z) ∉ Ω := by
          intro hmem
          apply hu
          rw [Metric.mem_ball, dist_zero_right]
          simpa [sub_add_cancel] using hmem.2
        rw [indicator_of_notMem hnot, indicator_of_notMem hu]
    · rw [indicator_of_notMem hz]
      have hzero : ∀ u : ℂ, Ω.indicator W_orig (z, u + -z) = 0 := by
        intro u
        have hnot : (z, u + -z) ∉ Ω := by
          intro hmem
          apply hz
          rw [Metric.mem_ball, dist_zero_right]
          exact hmem.1
        exact indicator_of_notMem hnot W_orig
      simp [hzero]
  simp_rw [h2]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
  have hW_meas : Measurable (fun p : ℂ × ℂ =>
      ENNReal.ofReal (‖F₀ (p.1, p.2 - p.1)‖ ^ 2 / (‖p.1‖ * (1 - Real.log ‖p.1‖)) ^ 2)) := by
    have hshear : Measurable (fun p : ℂ × ℂ => (p.1, p.2 - p.1)) :=
      measurable_fst.prodMk (measurable_snd.sub measurable_fst)
    exact hW_orig.comp hshear
  exact lintegral_lintegral_swap hW_meas.aemeasurable

private abbrev S_t (n : ℕ) : Set ℝ := Ioc (lowerRadius n) (upperRadius n)
private abbrev S_r : Set ℝ := Ioc (1 / 4 : ℝ) (1 / 2)
private abbrev S_a : Set ℝ := Ioo (-Real.pi) Real.pi
private noncomputable abbrev μ_t (n : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (S_t n)).prod (volume.restrict S_a)
private noncomputable abbrev μ_r : Measure (ℝ × ℝ) :=
  (volume.restrict S_r).prod (volume.restrict S_a)
private noncomputable abbrev μ_ann (n : ℕ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (μ_t n).prod μ_r

private noncomputable def H_ann (F : ℂ × ℂ → ℂ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal ‖Ω.indicator F (circleMap 0 p.2.1 p.2.2,
    circleMap 0 p.1.1 p.1.2 - circleMap 0 p.2.1 p.2.2)‖

private lemma measurable_H_ann {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    Measurable (H_ann F) := by
  have hF₀ : Measurable (Ω.indicator F) := measurable_indicator_of_extends hF
  have hmeas_cm : Measurable (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    have hcont : Continuous (fun p : ℝ × ℝ => (0 : ℂ) + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) := by
      fun_prop
    exact hcont.measurable
  have h1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => circleMap 0 p.2.1 p.2.2) :=
    hmeas_cm.comp measurable_snd
  have h2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => circleMap 0 p.1.1 p.1.2) :=
    hmeas_cm.comp measurable_fst
  exact ENNReal.measurable_ofReal.comp (hF₀.comp (h1.prodMk (h2.sub h1))).norm

private lemma annulus_L1_lower_bound {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    ENNReal.ofReal (Real.pi ^ 2 / 32) ≤ ∫⁻ p, H_ann F p ∂(μ_ann n) := by
  have hH_meas : Measurable (H_ann F) := measurable_H_ann hF
  rw [μ_ann, lintegral_prod _ hH_meas.aemeasurable]
  have h_inner_meas : Measurable (fun q : ℝ × ℝ => ∫⁻ s, H_ann F (q, s) ∂μ_r) :=
    hH_meas.lintegral_prod_right'
  rw [μ_t, lintegral_prod _ h_inner_meas.aemeasurable]
  have h_bound_t : ∀ t ∈ S_t n, ∀ φ ∈ S_a,
      ENNReal.ofReal ((Real.pi / 16) * ((n : ℝ) + 1)) ≤ ∫⁻ s, H_ann F ((t, φ), s) ∂μ_r := by
    intro t ht φ _
    have ht_pos : 0 < t := lt_trans (lowerRadius_pos n) ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (upperRadius_lt_one n)
    have hu_norm : ‖circleMap 0 t φ‖ = t := by
      rw [norm_circleMap_zero, abs_of_pos ht_pos]
    have hu_lt1 : ‖circleMap 0 t φ‖ < 1 := by rw [hu_norm]; exact ht_lt1
    have hHs : Measurable (fun s : ℝ × ℝ => H_ann F ((t, φ), s)) :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    rw [μ_r, lintegral_prod _ hHs.aemeasurable]
    have h_bound_r : ∀ r ∈ S_r,
        ENNReal.ofReal ((Real.pi / 4) * ((n : ℝ) + 1)) ≤
          ∫⁻ θ in S_a, H_ann F ((t, φ), (r, θ)) := by
      intro r hr
      have hcongr : ∀ θ ∈ S_a,
          H_ann F ((t, φ), (r, θ)) = ENNReal.ofReal ‖pullShear F (circleMap 0 r θ) (circleMap 0 t φ)‖ := by
        intro θ _
        have hr_pos : 0 < r := by linarith [hr.1]
        have hmem : (circleMap 0 r θ, circleMap 0 t φ - circleMap 0 r θ) ∈ Ω := by
          refine ⟨?_, ?_⟩
          · rw [norm_circleMap_zero, abs_of_pos hr_pos]; linarith [hr.2]
          · simpa [sub_add_cancel] using hu_lt1
        simp [H_ann, pullShear, indicator_of_mem hmem]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      refine le_trans ?_ (cauchy_bound_circle hF hu_lt1 hr.1 hr.2)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hu_norm]
      have hpow : (1 / 2 : ℝ) ≤ t ^ n :=
        le_trans (lowerRadius_pow_ge_half n) (pow_le_pow_left₀ (lowerRadius_pos n).le ht.1.le n)
      have hpos : 0 ≤ (Real.pi / 2) * ((n : ℝ) + 1) := by positivity
      nlinarith
    calc
      ENNReal.ofReal ((Real.pi / 16) * ((n : ℝ) + 1))
          = ENNReal.ofReal ((Real.pi / 4) * ((n : ℝ) + 1)) * ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      _ = ∫⁻ _ in S_r, ENNReal.ofReal ((Real.pi / 4) * ((n : ℝ) + 1)) := by
        rw [setLIntegral_const, S_r, Real.volume_Ioc]
        norm_num
      _ ≤ ∫⁻ r in S_r, ∫⁻ θ in S_a, H_ann F ((t, φ), (r, θ)) :=
        setLIntegral_mono' measurableSet_Ioc h_bound_r
  have h_step1 : ∀ t ∈ S_t n,
      ENNReal.ofReal ((Real.pi ^ 2 / 8) * ((n : ℝ) + 1)) ≤
        ∫⁻ φ in S_a, ∫⁻ s, H_ann F ((t, φ), s) ∂μ_r := by
    intro t ht
    calc
      ENNReal.ofReal ((Real.pi ^ 2 / 8) * ((n : ℝ) + 1))
          = ENNReal.ofReal ((Real.pi / 16) * ((n : ℝ) + 1)) * ENNReal.ofReal (2 * Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      _ = ∫⁻ _ in S_a, ENNReal.ofReal ((Real.pi / 16) * ((n : ℝ) + 1)) := by
        rw [setLIntegral_const, S_a, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
      _ ≤ ∫⁻ φ in S_a, ∫⁻ s, H_ann F ((t, φ), s) ∂μ_r :=
        setLIntegral_mono' measurableSet_Ioo (h_bound_t t ht)
  calc
    ENNReal.ofReal (Real.pi ^ 2 / 32)
        = ENNReal.ofReal ((Real.pi ^ 2 / 8) * ((n : ℝ) + 1)) *
            ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    _ = ∫⁻ _ in S_t n, ENNReal.ofReal ((Real.pi ^ 2 / 8) * ((n : ℝ) + 1)) := by
      rw [setLIntegral_const, S_t, Real.volume_Ioc, upperRadius_sub_lowerRadius]
    _ ≤ ∫⁻ t in S_t n, ∫⁻ φ in S_a, ∫⁻ s, H_ann F ((t, φ), s) ∂μ_r :=
      setLIntegral_mono' measurableSet_Ioc h_step1

private lemma annulus_measure_univ (n : ℕ) :
    μ_ann n univ = ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1))) := by
  have hμt : μ_t n univ = ENNReal.ofReal (Real.pi / (2 * ((n : ℝ) + 1))) := by
    rw [μ_t, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, S_t, S_a, Real.volume_Ioc, Real.volume_Ioo,
      upperRadius_sub_lowerRadius, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hμr : μ_r univ = ENNReal.ofReal (Real.pi / 2) := by
    rw [μ_r, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, S_r, S_a, Real.volume_Ioc, Real.volume_Ioo,
      show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
      show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [μ_ann, ← univ_prod_univ, Measure.prod_prod, hμt, hμr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma annulus_L2_lower_bound {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    ENNReal.ofReal ((Real.pi ^ 2 / 256) * ((n : ℝ) + 1)) ≤ ∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n) := by
  have hH_meas : Measurable (H_ann F) := measurable_H_ann hF
  have hL1 := annulus_L1_lower_bound hF
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ_ann n) Real.HolderConjugate.two_two
    hH_meas.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hholder
  have hsq := ENNReal.rpow_le_rpow (le_trans hL1 hholder) (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  have hrpow2 : (∫⁻ p, H_ann F p ^ (2 : ℝ) ∂(μ_ann n)) = ∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n) := by
    refine lintegral_congr fun p => ENNReal.rpow_two (H_ann F p)
  rw [hrpow2, ENNReal.rpow_two, annulus_measure_univ] at hsq
  have hscale :
      ENNReal.ofReal (4 * ((n : ℝ) + 1) / Real.pi ^ 2) *
          (ENNReal.ofReal (Real.pi ^ 2 / 32)) ^ 2 ≤
        ENNReal.ofReal (4 * ((n : ℝ) + 1) / Real.pi ^ 2) *
          ((∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n)) * ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1)))) :=
    mul_le_mul_right hsq _
  have hlhs : ENNReal.ofReal (4 * ((n : ℝ) + 1) / Real.pi ^ 2) *
      (ENNReal.ofReal (Real.pi ^ 2 / 32)) ^ 2 =
      ENNReal.ofReal ((Real.pi ^ 2 / 256) * ((n : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  have hrhs : ENNReal.ofReal (4 * ((n : ℝ) + 1) / Real.pi ^ 2) *
      ((∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n)) * ENNReal.ofReal (Real.pi ^ 2 / (4 * ((n : ℝ) + 1)))) =
      ∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n) := by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hprod1 : 4 * ((n : ℝ) + 1) / Real.pi ^ 2 * (Real.pi ^ 2 / (4 * ((n : ℝ) + 1))) = 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpi, hn]
    rw [hprod1, ENNReal.ofReal_one, mul_one]
  rw [hlhs, hrhs] at hscale
  exact hscale

private noncomputable def W_ann (F : ℂ × ℂ → ℂ) (z u : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Ω.indicator F (z, u - z)‖ ^ 2 / (‖z‖ * (1 - Real.log ‖z‖)) ^ 2)

private lemma measurable_W_ann {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    Measurable (fun p : ℂ × ℂ => W_ann F p.1 p.2) := by
  have hF₀ : Measurable (Ω.indicator F) := measurable_indicator_of_extends hF
  refine ENNReal.measurable_ofReal.comp ?_
  have hshear : Measurable (fun p : ℂ × ℂ => (p.1, p.2 - p.1)) :=
    measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  have hnorm1 : Measurable (fun p : ℂ × ℂ => ‖p.1‖) := continuous_norm.measurable.comp measurable_fst
  exact (((hF₀.comp hshear).norm).pow_const 2).div
    ((hnorm1.mul (measurable_const.sub (Real.measurable_log.comp hnorm1))).pow_const 2)

private lemma pointwise_weight_bound (F : ℂ × ℂ → ℂ) {t φ r θ : ℝ}
    (hr0 : 1 / 4 < r) (hr1 : r ≤ 1 / 2) (ht0 : 1 / 2 ≤ t) :
    ENNReal.ofReal (1 / 32 : ℝ) * (H_ann F ((t, φ), (r, θ))) ^ 2 ≤
      ENNReal.ofReal t * (ENNReal.ofReal r * W_ann F (circleMap 0 r θ) (circleMap 0 t φ)) := by
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t := by linarith
  have hnorm_r : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr_pos]
  unfold H_ann W_ann
  dsimp only
  rw [hnorm_r]
  have hv_nonneg : 0 ≤ ‖Ω.indicator F (circleMap 0 r θ, circleMap 0 t φ - circleMap 0 r θ)‖ ^ 2 :=
    sq_nonneg _
  have hlhs_eq : ENNReal.ofReal (1 / 32 : ℝ) *
      ENNReal.ofReal ‖Ω.indicator F (circleMap 0 r θ, circleMap 0 t φ - circleMap 0 r θ)‖ ^ 2 =
      ENNReal.ofReal ((1 / 32 : ℝ) *
        ‖Ω.indicator F (circleMap 0 r θ, circleMap 0 t φ - circleMap 0 r θ)‖ ^ 2) := by
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
  have hrhs_eq : ENNReal.ofReal t * (ENNReal.ofReal r *
      ENNReal.ofReal (‖Ω.indicator F (circleMap 0 r θ, circleMap 0 t φ - circleMap 0 r θ)‖ ^ 2 /
        (r * (1 - Real.log r)) ^ 2)) =
      ENNReal.ofReal (t * r *
        (‖Ω.indicator F (circleMap 0 r θ, circleMap 0 t φ - circleMap 0 r θ)‖ ^ 2 /
          (r * (1 - Real.log r)) ^ 2)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul ht_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg ht_pos.le hr_pos.le)]
  rw [hlhs_eq, hrhs_eq]
  exact ENNReal.ofReal_le_ofReal (weight_lower_bound hr0 hr1 ht0 hv_nonneg)

private lemma inner_weight_bound_1 {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {t φ : ℝ} (ht : t ∈ S_t n) :
    ∫⁻ s, ENNReal.ofReal (1 / 32 : ℝ) * (H_ann F ((t, φ), s)) ^ 2 ∂μ_r ≤
      ∫⁻ r in S_r, ∫⁻ θ in S_a,
        ENNReal.ofReal t * (ENNReal.ofReal r * W_ann F (circleMap 0 r θ) (circleMap 0 t φ)) := by
  have hH_meas : Measurable (H_ann F) := measurable_H_ann hF
  have ht_ge : (1 / 2 : ℝ) ≤ t := le_trans (lowerRadius_ge_half n) ht.1.le
  have hHs2 : Measurable (fun s : ℝ × ℝ => ENNReal.ofReal (1 / 32 : ℝ) * (H_ann F ((t, φ), s)) ^ 2) :=
    ((hH_meas.pow_const 2).const_mul (ENNReal.ofReal (1 / 32 : ℝ))).comp
      (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hHs2.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  refine setLIntegral_mono' measurableSet_Ioo fun θ _ =>
    pointwise_weight_bound F hr.1 hr.2 ht_ge

private lemma measurable_W_ann_left {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) (u : ℂ) :
    Measurable (fun z : ℂ => W_ann F z u) := by
  have hF₀ : Measurable (Ω.indicator F) := measurable_indicator_of_extends hF
  refine ENNReal.measurable_ofReal.comp ?_
  have hshear : Measurable (fun z : ℂ => (z, u - z)) :=
    measurable_id.prodMk (measurable_const.sub measurable_id)
  have hnorm1 : Measurable (fun z : ℂ => ‖z‖) := continuous_norm.measurable
  exact (((hF₀.comp hshear).norm).pow_const 2).div
    ((hnorm1.mul (measurable_const.sub (Real.measurable_log.comp hnorm1))).pow_const 2)

private lemma polar_ball_lintegral_mul_ge {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r in Ioc a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        c * (ENNReal.ofReal r * f (circleMap 0 r θ)) ≤
      c * ∫⁻ z in Metric.ball (0 : ℂ) 1, f z := by
  calc
    ∫⁻ r in Ioc a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        c * (ENNReal.ofReal r * f (circleMap 0 r θ))
        = ∫⁻ r in Ioc a b, c * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r * f (circleMap 0 r θ) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      exact lintegral_const_mul' c _ hc
    _ = c * ∫⁻ r in Ioc a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * f (circleMap 0 r θ) :=
      lintegral_const_mul' c _ hc
    _ ≤ c * ∫⁻ z in Metric.ball (0 : ℂ) 1, f z :=
      mul_le_mul_right (polar_ball_lintegral_ge ha hb hf) c

private lemma inner_weight_bound_2 {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {t φ : ℝ} :
    ∫⁻ r in S_r, ∫⁻ θ in S_a,
        ENNReal.ofReal t * (ENNReal.ofReal r * W_ann F (circleMap 0 r θ) (circleMap 0 t φ)) ≤
      ENNReal.ofReal t * ∫⁻ z in Metric.ball (0 : ℂ) 1, W_ann F z (circleMap 0 t φ) :=
  polar_ball_lintegral_mul_ge (by norm_num) (by norm_num) ENNReal.ofReal_ne_top
    (measurable_W_ann_left hF (circleMap 0 t φ))

private lemma inner_weight_bound {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F)
    {t φ : ℝ} (ht : t ∈ S_t n) :
    ∫⁻ s, ENNReal.ofReal (1 / 32 : ℝ) * (H_ann F ((t, φ), s)) ^ 2 ∂μ_r ≤
      ENNReal.ofReal t * ∫⁻ z in Metric.ball (0 : ℂ) 1, W_ann F z (circleMap 0 t φ) :=
  (inner_weight_bound_1 hF ht).trans (inner_weight_bound_2 hF)

private lemma euclideanWeightedCost_lower_bound {n : ℕ} {F : ℂ × ℂ → ℂ} (hF : Extends n F) :
    ENNReal.ofReal ((Real.pi ^ 2 / 8192) * ((n : ℝ) + 1)) ≤ euclideanWeightedCost F := by
  have hH_meas : Measurable (H_ann F) := measurable_H_ann hF
  have hstepD : ENNReal.ofReal (1 / 32 : ℝ) * (∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n)) ≤
      euclideanWeightedCost F := by
    have hH2_mul : Measurable (fun p => ENNReal.ofReal (1 / 32 : ℝ) * (H_ann F p) ^ 2) :=
      (hH_meas.pow_const 2).const_mul (ENNReal.ofReal (1 / 32 : ℝ))
    rw [← lintegral_const_mul _ (hH_meas.pow_const 2)]
    rw [lintegral_prod _ hH2_mul.aemeasurable]
    have h_inner2 : Measurable (fun q : ℝ × ℝ =>
        ∫⁻ s, ENNReal.ofReal (1 / 32 : ℝ) * (H_ann F (q, s)) ^ 2 ∂μ_r) :=
      hH2_mul.lintegral_prod_right'
    rw [lintegral_prod _ h_inner2.aemeasurable]
    rw [euclideanWeightedCost_eq_iterated hF]
    have h_outer_meas : Measurable (fun u : ℂ => ∫⁻ z in Metric.ball (0 : ℂ) 1, W_ann F z u) :=
      ((measurable_W_ann hF).comp measurable_swap).lintegral_prod_right'
    refine le_trans ?_ (polar_ball_lintegral_ge (lowerRadius_pos n) (upperRadius_lt_one n) h_outer_meas)
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    refine setLIntegral_mono' measurableSet_Ioo fun φ _ => inner_weight_bound hF ht
  calc
    ENNReal.ofReal ((Real.pi ^ 2 / 8192) * ((n : ℝ) + 1))
        = ENNReal.ofReal (1 / 32 : ℝ) * ENNReal.ofReal ((Real.pi ^ 2 / 256) * ((n : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    _ ≤ ENNReal.ofReal (1 / 32 : ℝ) * (∫⁻ p, (H_ann F p) ^ 2 ∂(μ_ann n)) :=
      mul_le_mul_right (annulus_L2_lower_bound hF) _
    _ ≤ euclideanWeightedCost F := hstepD

private lemma jetNormSq_le_volume_ball (n : ℕ) :
    jetNormSq n ≤ volume (Metric.ball (0 : ℂ) 1) := by
  unfold jetNormSq
  calc
    ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖w ^ (n + 1)‖ ^ 2)
        ≤ ∫⁻ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw => ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      have h1 : ‖w ^ (n + 1)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg w) hw.le
      have h2 : ‖w ^ (n + 1)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w ^ (n + 1))]
      exact le_trans (ENNReal.ofReal_le_ofReal h2) (by simp)
    _ = volume (Metric.ball (0 : ℂ) 1) := by
      rw [setLIntegral_const, one_mul]

end OMA.P_mo_373418

theorem OMA.solution : type_of% @OMA.S_mo_373418.main := by
  rintro ⟨C, hC, h⟩
  have hvol_lt_top : volume (Metric.ball (0 : ℂ) 1) < ⊤ := measure_ball_lt_top
  have hbound_ne_top : ENNReal.ofReal C * volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt_top.ne
  let M : ℝ := (ENNReal.ofReal C * volume (Metric.ball (0 : ℂ) 1)).toReal
  have hc_pos : (0 : ℝ) < Real.pi ^ 2 / 8192 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (Real.pi ^ 2 / 8192))
  obtain ⟨F, hF, hcost⟩ := h n
  have hlow := OMA.P_mo_373418.euclideanWeightedCost_lower_bound hF
  have hjet := OMA.P_mo_373418.jetNormSq_le_volume_ball n
  have hchain : ENNReal.ofReal ((Real.pi ^ 2 / 8192) * ((n : ℝ) + 1)) ≤
      ENNReal.ofReal C * volume (Metric.ball (0 : ℂ) 1) :=
    hlow.trans (hcost.trans (mul_le_mul_right hjet _))
  have hreal : (Real.pi ^ 2 / 8192) * ((n : ℝ) + 1) ≤ M := by
    have hto := ENNReal.toReal_mono hbound_ne_top hchain
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  have hlt : M < (n : ℝ) * (Real.pi ^ 2 / 8192) := (div_lt_iff₀ hc_pos).mp hn
  nlinarith
