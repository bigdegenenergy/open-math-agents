import OMAStatements.S_mo_294394

namespace OMA.P_mo_294394

open OMA.S_mo_294394 MeasureTheory
open scoped FourierTransform

private theorem moment_pos (k : ℕ) {f : SchwartzMap ℝ ℂ} (hf : f ≠ 0) :
    0 < moment k f := by
  let density (x : ℝ) := |x| ^ k * ‖f x‖ ^ 2
  have hc : Continuous density := (continuous_abs.pow _).mul (f.continuous.norm.pow _)
  have hn (x : ℝ) : 0 ≤ density x := by dsimp [density]; positivity
  have hi : Integrable density := by
    apply ((f.integrable_pow_mul volume k).const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      hc.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    calc
      density x = ‖f x‖ * (‖x‖ ^ k * ‖f x‖) := by
        simp only [density, Real.norm_eq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ x) (by positivity)
  have hx : ∃ x : ℝ, x ≠ 0 ∧ f x ≠ 0 := by
    by_contra! h
    apply hf
    have hz : Set.EqOn (f : ℝ → ℂ) (fun _ => 0) ({0}ᶜ : Set ℝ) :=
      fun x hx => h x (by simpa using hx)
    have hz' := hz.closure f.continuous continuous_const
    rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at hz'
    ext x
    simpa using hz' (Set.mem_univ x)
  obtain ⟨x, hx, hfx⟩ := hx
  exact integral_pos_of_integrable_nonneg_nonzero hc hi hn
    (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hx)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hfx)))

private theorem position_pos {f : SchwartzMap ℝ ℂ} (hf : f ≠ 0) :
    0 < position f :=
  div_pos (moment_pos 1 hf) (moment_pos 0 hf)

private theorem momentum_pos {f : SchwartzMap ℝ ℂ} (hf : f ≠ 0) :
    0 < momentum f := by
  have hFourier : (𝓕 f : SchwartzMap ℝ ℂ) ≠ 0 := by
    intro h
    apply hf
    apply (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ ℂ)).injective
    simpa using h
  exact mul_pos (mul_pos two_pos Real.pi_pos) (position_pos hFourier)

private noncomputable def dilate (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')) f

private theorem dilate_apply (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    dilate a ha f x = f (a * x) := by
  simp [dilate, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]

private theorem dilate_ne_zero {a : ℝ} (ha : 0 < a) {f : SchwartzMap ℝ ℂ} (hf : f ≠ 0) :
    dilate a ha f ≠ 0 := by
  intro h
  apply hf
  ext x
  have hx := congrArg (fun g : SchwartzMap ℝ ℂ => g (a⁻¹ * x)) h
  simpa [dilate_apply, ← mul_assoc, ha.ne'] using hx

private theorem moment_dilate (k : ℕ) (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    moment k (dilate a ha f) = a⁻¹ * (a⁻¹ ^ k * moment k f) := by
  calc
    _ = ∫ x : ℝ, a⁻¹ ^ k * (|a * x| ^ k * ‖f (a * x)‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [dilate_apply, ← mul_assoc, ← mul_pow, ← abs_of_pos (inv_pos.mpr ha), ← abs_mul,
        ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun x => a⁻¹ ^ k * (|x| ^ k * ‖f x‖ ^ 2)),
        abs_of_pos (inv_pos.mpr ha), smul_eq_mul, integral_const_mul, moment]

private theorem position_dilate (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    position (dilate a ha f) = a⁻¹ * position f := by
  simp only [position, moment_dilate, pow_zero, pow_one, one_mul,
    mul_div_mul_left _ _ (inv_ne_zero ha.ne'), mul_div_assoc]

private theorem moment_smul (k : ℕ) (c : ℂ) (f : SchwartzMap ℝ ℂ) :
    moment k (c • f) = ‖c‖ ^ 2 * moment k f := by
  rw [moment, moment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

private theorem position_smul {c : ℂ} (hc : c ≠ 0) (f : SchwartzMap ℝ ℂ) :
    position (c • f) = position f := by
  simp only [position, moment_smul, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))]

private theorem fourier_dilate (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    𝓕 (dilate a ha f) = ((a⁻¹ : ℝ) : ℂ) • dilate a⁻¹ (inv_pos.mpr ha) (𝓕 f) := by
  ext ξ
  simp only [smul_apply, dilate_apply]
  change 𝓕 ((dilate a ha f : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ =
    ((a⁻¹ : ℝ) : ℂ) • 𝓕 (f : ℝ → ℂ) (a⁻¹ * ξ)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * (a * x) * (a⁻¹ * ξ)) * Complex.I) • f (a * x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [dilate_apply]
      congr 3
      apply congrArg Complex.ofReal
      calc
        -2 * Real.pi * x * ξ =
            (-2 * Real.pi * x * ξ) * (a * a⁻¹) := by simp [ha.ne']
        _ = _ := by ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left
        (fun y => Complex.exp (↑(-2 * Real.pi * y * (a⁻¹ * ξ)) * Complex.I) • f y),
        abs_of_pos (inv_pos.mpr ha)]
      rfl

private theorem momentum_dilate (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    momentum (dilate a ha f) = a * momentum f := by
  unfold momentum
  rw [fourier_dilate, position_smul (by exact_mod_cast inv_ne_zero ha.ne'),
    position_dilate, inv_inv]
  ring

private theorem exists_schwartz_ne_zero : ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let f : SchwartzMap ℝ ℂ :=
    (b.hasCompactSupport.comp_left (by simp : Complex.ofReal 0 = 0)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨f, ?_⟩
  intro h
  have hz : f 0 = 0 := by simp [h]
  change (b 0 : ℂ) = 0 at hz
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hz
  norm_num at hz

private theorem balanced_energy {f : SchwartzMap ℝ ℂ} (hf : f ≠ 0) :
    ∃ g : SchwartzMap ℝ ℂ, g ≠ 0 ∧
      (position g + momentum g) ^ 2 = 4 * (position f * momentum f) := by
  have hx := position_pos hf
  have hp := momentum_pos hf
  let a := Real.sqrt (position f / momentum f)
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hx hp)
  have ha2 : a ^ 2 = position f / momentum f := Real.sq_sqrt (div_nonneg hx.le hp.le)
  have heq : a ^ 2 * momentum f = position f := by
    rw [ha2, div_mul_cancel₀ _ hp.ne']
  refine ⟨dilate a ha f, dilate_ne_zero ha hf, ?_⟩
  rw [position_dilate, momentum_dilate]
  calc
    (a⁻¹ * position f + a * momentum f) ^ 2 =
        (a * momentum f + a * momentum f) ^ 2 := by
      congr 2
      rw [← heq, ← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ = 4 * (position f * momentum f) := by rw [← heq]; ring

end OMA.P_mo_294394

open OMA.S_mo_294394 OMA.P_mo_294394 in
theorem OMA.solution : type_of% @OMA.S_mo_294394.main := by
  let energies : Set ℝ :=
    {e | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ position f + momentum f = e}
  have he (f : SchwartzMap ℝ ℂ) (hf : f ≠ 0) : position f + momentum f ∈ energies :=
    ⟨f, hf, rfl⟩
  obtain ⟨f₀, hf₀⟩ := exists_schwartz_ne_zero
  have hne : energies.Nonempty := ⟨_, he f₀ hf₀⟩
  have hbdd : BddBelow energies := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (add_pos (position_pos hf) (momentum_pos hf)).le
  have hg0 : 0 ≤ groundEnergy := le_csInf hne (by
    rintro _ ⟨f, hf, rfl⟩
    exact (add_pos (position_pos hf) (momentum_pos hf)).le)
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hbalance⟩ := balanced_energy hf
    have hle : groundEnergy ≤ position g + momentum g := csInf_le hbdd (he g hg)
    have hsq := pow_le_pow_left₀ hg0 hle 2
    rw [hbalance] at hsq
    unfold uncertainty
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    calc
      Real.pi * groundEnergy ^ 2 ≤ Real.pi * (4 * (position f * momentum f)) :=
        mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      _ = Real.pi * (position f * momentum f) * 4 := by ring
  · intro c hc
    by_cases h : 0 ≤ c
    · let r := Real.sqrt (4 * c / Real.pi)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = 4 * c / Real.pi := Real.sq_sqrt (by positivity)
      have hr : r ≤ groundEnergy := by
        apply le_csInf hne
        rintro _ ⟨f, hf, rfl⟩
        have hpos := position_pos hf
        have hmom := momentum_pos hf
        have hprod : c ≤ uncertainty f := hc ⟨f, hf, rfl⟩
        have hsq : r ^ 2 ≤ (position f + momentum f) ^ 2 := by
          rw [hr2, div_le_iff₀ Real.pi_pos]
          unfold uncertainty at hprod
          have hdiff := mul_nonneg Real.pi_pos.le (sq_nonneg (position f - momentum f))
          linarith only [show 4 * c ≤ 4 * (Real.pi * (position f * momentum f)) by linarith,
            hdiff]
        by_contra! hlt
        exact (not_lt_of_ge hsq)
          (pow_lt_pow_left₀ hlt (add_nonneg hpos.le hmom.le) (by norm_num))
      have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2) Real.pi_pos.le
      rw [hr2] at hs
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      calc
        c * 4 = Real.pi * (4 * c / Real.pi) := by field_simp
        _ ≤ _ := hs
    · exact (lt_of_not_ge h).le.trans (by positivity)
