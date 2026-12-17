import OMAStatements.S_mo_298331

open OMA.S_mo_298331
open MeasureTheory Filter Metric Set
open scoped BigOperators ENNReal Topology Real

namespace OMA.P_mo_298331

/-! ### Basic properties of parameterDensity and parameterLaw -/

lemma parameterDensity_pos (a : ℂ) : 0 < parameterDensity a := by
  unfold parameterDensity
  positivity

lemma parameterDensity_nonneg (a : ℂ) : 0 ≤ parameterDensity a :=
  (parameterDensity_pos a).le

lemma parameterDensity_le_inv_pi (a : ℂ) : parameterDensity a ≤ Real.pi⁻¹ := by
  unfold parameterDensity
  rw [one_div, ← mul_one Real.pi⁻¹, mul_inv_rev, mul_comm]
  have h1 : (1 : ℝ) ≤ (1 + ‖a‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖a‖]
  have h2 : ((1 + ‖a‖ ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr Real.pi_pos.le)

lemma continuous_parameterDensity : Continuous parameterDensity := by
  unfold parameterDensity
  refine continuous_const.div ?_ (fun a => by positivity)
  exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow 2)

lemma measurable_parameterDensity : Measurable parameterDensity :=
  continuous_parameterDensity.measurable

lemma parameterDensity_lipschitz (a b : ℂ) :
    |parameterDensity a - parameterDensity b| ≤ 2 * ‖a - b‖ := by
  unfold parameterDensity
  set r := ‖a‖
  set s := ‖b‖
  have hr : 0 ≤ r := norm_nonneg a
  have hs : 0 ≤ s := norm_nonneg b
  set A := 1 + r ^ 2
  set B := 1 + s ^ 2
  have hA : 1 ≤ A := by nlinarith
  have hB : 1 ≤ B := by nlinarith
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hdiff :
      1 / (Real.pi * A ^ 2) - 1 / (Real.pi * B ^ 2) =
        (s - r) * ((r + s) * (A + B)) / (Real.pi * A ^ 2 * B ^ 2) := by
    have h1 : Real.pi * A ^ 2 ≠ 0 := by positivity
    have h2 : Real.pi * B ^ 2 ≠ 0 := by positivity
    field_simp
    dsimp [A, B]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi * A ^ 2 * B ^ 2)]
  have hnum : |(r + s) * (A + B)| ≤ 2 * (Real.pi * A ^ 2 * B ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    have hrs : r + s ≤ (A + B) / 2 := by dsimp [A, B]; nlinarith [sq_nonneg (r - 1), sq_nonneg (s - 1)]
    have hAB : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
    have hprod : A ^ 2 + B ^ 2 ≤ 2 * A ^ 2 * B ^ 2 := by nlinarith [sq_nonneg (A - 1), sq_nonneg (B - 1)]
    nlinarith
  have hdiv : |s - r| * |(r + s) * (A + B)| / (Real.pi * A ^ 2 * B ^ 2) ≤ 2 * |s - r| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (s - r)]
  have htri : |s - r| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le a b
  linarith

lemma integral_Ioi_r_div_one_add_sq_sq :
    ∫ r in Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 2 = 1 / 2 := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(2 * (1 + x ^ 2))⁻¹) (r / (1 + r ^ 2) ^ 2) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => 2 * (1 + x ^ 2)) (2 * (2 * r)) r := by
      have := ((hasDerivAt_pow 2 r).const_add 1).const_mul 2
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => (2 * (1 + x ^ 2))⁻¹)
        (-(2 * (2 * r)) / (2 * (1 + r ^ 2)) ^ 2) r :=
      h1.inv (by positivity)
    exact h2.neg.congr_deriv (by
      have hne : 1 + r ^ 2 ≠ 0 := by positivity
      field_simp)
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r / (1 + r ^ 2) ^ 2 :=
    fun r hr => div_nonneg (le_of_lt hr) (by positivity)
  have htend : Tendsto (fun x : ℝ => -(2 * (1 + x ^ 2))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 2 * (1 + x ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  simpa using h

lemma lintegral_parameterDensity :
    ∫⁻ a : ℂ, ENNReal.ofReal (parameterDensity a) = 1 := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, smul_eq_mul]
  have hmeas_pc : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      ext p; simp
    rw [this]
    fun_prop
  have hprod' :
      (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * ENNReal.ofReal (parameterDensity (Complex.polarCoord.symm p))) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (Real.pi * (1 + r ^ 2) ^ 2))) *
        volume (Ioo (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · rw [← lintegral_mul_const _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hr0 : 0 ≤ r := le_of_lt hr
      have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * ENNReal.ofReal (parameterDensity (Complex.polarCoord.symm (r, θ))) =
            ENNReal.ofReal (r / (Real.pi * (1 + r ^ 2) ^ 2)) := by
        intro θ _
        rw [← ENNReal.ofReal_mul hr0]
        congr 1
        unfold parameterDensity
        rw [Complex.norm_polarCoord_symm, abs_of_nonneg hr0]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const]
    · exact ((measurable_fst.ennreal_ofReal).mul
        ((measurable_parameterDensity.comp hmeas_pc).ennreal_ofReal)).aemeasurable
  rw [hprod', Real.volume_Ioo]
  have h1 :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (Real.pi * (1 + r ^ 2) ^ 2)) =
        ENNReal.ofReal (1 / (2 * Real.pi)) := by
    have hint : IntegrableOn (fun r : ℝ => r / (Real.pi * (1 + r ^ 2) ^ 2)) (Ioi 0) volume := by
      have h1 : IntegrableOn (fun r : ℝ => r / (1 + r ^ 2) ^ 2) (Ioi 0) volume := by
        have hderiv : ∀ r ∈ Ici (0 : ℝ),
            HasDerivAt (fun x : ℝ => -(2 * (1 + x ^ 2))⁻¹) (r / (1 + r ^ 2) ^ 2) r := by
          intro r _
          have h1 := ((hasDerivAt_pow 2 r).const_add 1).const_mul 2
          have h2 := (h1.inv (by positivity)).neg
          exact h2.congr_deriv (by
            have hne : 1 + r ^ 2 ≠ 0 := by positivity
            field_simp
            norm_num)
        have htend : Tendsto (fun x : ℝ => -(2 * (1 + x ^ 2))⁻¹) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => 2 * (1 + x ^ 2)) atTop atTop :=
            Tendsto.const_mul_atTop (by positivity)
              (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))
          simpa using (tendsto_inv_atTop_zero.comp h1).neg
        exact integrableOn_Ioi_deriv_of_nonneg' hderiv
          (fun r hr => div_nonneg (le_of_lt hr) (by positivity)) htend
      have heq : (fun r : ℝ => r / (Real.pi * (1 + r ^ 2) ^ 2)) =
          fun r => Real.pi⁻¹ * (r / (1 + r ^ 2) ^ 2) := by
        ext r; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [heq]
      exact h1.const_mul Real.pi⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      have : (fun r : ℝ => r / (Real.pi * (1 + r ^ 2) ^ 2)) =
          fun r => Real.pi⁻¹ * (r / (1 + r ^ 2) ^ 2) := by
        ext r; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [this, integral_const_mul, integral_Ioi_r_div_one_add_sq_sq]
      ring
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => div_nonneg (le_of_lt hr) (by positivity))
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : 1 / (2 * Real.pi) * (Real.pi - -Real.pi) = 1 := by
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [h2, ENNReal.ofReal_one]

lemma isProbabilityMeasure_parameterLaw : IsProbabilityMeasure parameterLaw := by
  refine ⟨?_⟩
  unfold parameterLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_parameterDensity

lemma integrable_parameterDensity : Integrable parameterDensity volume := by
  refine ⟨continuous_parameterDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall parameterDensity_nonneg)]
  rw [lintegral_parameterDensity]
  exact ENNReal.one_lt_top

lemma integral_parameterDensity : ∫ a : ℂ, parameterDensity a = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal integrable_parameterDensity
    (Eventually.of_forall parameterDensity_nonneg)
  rw [lintegral_parameterDensity] at h
  have hnn : 0 ≤ ∫ a : ℂ, parameterDensity a :=
    integral_nonneg parameterDensity_nonneg
  exact ENNReal.ofReal_eq_one.mp h

/-! ### Complex linear and inversion change of variables -/

lemma det_mul_complex_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap 0 0 = c.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap 1 0 = c.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap 0 1 = -c.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap 1 1 = c.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma hasFDerivAt_mul_of_hasDerivAt {f : ℂ → ℂ} {c x : ℂ} (h : HasDerivAt f c x) :
    HasFDerivAt f ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) x := by
  have heq : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c = ContinuousLinearMap.mul ℂ ℂ c := by
    ext z; simp [mul_comm]
  rw [← heq]
  exact h.hasFDerivAt.restrictScalars ℝ

lemma lintegral_comp_mul_sub_complex {u : ℂ} (hu : u ≠ 0) (z : ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ b : ℂ, g (-u * (b - z)) =
      ENNReal.ofReal (‖u‖ ^ 2)⁻¹ * ∫⁻ w : ℂ, g w := by
  let f : ℂ → ℂ := fun b => -u * (b - z)
  have hf_deriv : ∀ b ∈ (univ : Set ℂ),
      HasFDerivWithinAt f ((ContinuousLinearMap.mul ℂ ℂ (-u)).restrictScalars ℝ) univ b := by
    intro b _
    have h1 : HasDerivAt f (-u) b := by
      have := ((hasDerivAt_id b).sub_const z).const_mul (-u)
      simpa [f] using this
    exact (hasFDerivAt_mul_of_hasDerivAt h1).hasFDerivWithinAt
  have hf_inj : InjOn f univ := by
    intro b₁ _ b₂ _ h
    dsimp [f] at h
    have h' : b₁ - z = b₂ - z := mul_left_cancel₀ (neg_ne_zero.mpr hu) h
    exact sub_left_inj.mp h'
  have hf_img : f '' univ = univ := by
    ext w
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨z - w / u, ?_⟩
    dsimp [f]
    field_simp
    ring
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    hf_deriv hf_inj g
  rw [hf_img, Measure.restrict_univ] at hchg
  simp_rw [det_mul_complex_restrictScalars, norm_neg, abs_of_nonneg (sq_nonneg ‖u‖)] at hchg
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [inv_mul_cancel₀ hu2, ENNReal.ofReal_one, one_mul]

lemma integral_comp_neg_div_complex {w : ℂ} (hw : w ≠ 0) {s : Set ℂ}
    (hs : MeasurableSet s) (hs0 : (0 : ℂ) ∉ s) (g : ℂ → ℝ) :
    ∫ u in (fun v : ℂ => -w / v) '' s, g u =
      ∫ v in s, (‖w‖ ^ 2 / ‖v‖ ^ 4) * g (-w / v) := by
  let f : ℂ → ℂ := fun v => -w / v
  have hf_deriv : ∀ v ∈ s,
      HasFDerivWithinAt f ((ContinuousLinearMap.mul ℂ ℂ (w / v ^ 2)).restrictScalars ℝ) s v := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => hs0 (h ▸ hv)
    have h1 : HasDerivAt f (w / v ^ 2) v := by
      have h0 := (hasDerivAt_inv hv0).const_mul (-w)
      have hf_eq : f = fun y => -w * y⁻¹ := by ext x; simp [f, div_eq_mul_inv]
      rw [hf_eq]
      exact h0.congr_deriv (by rw [div_eq_mul_inv]; ring)
    exact (hasFDerivAt_mul_of_hasDerivAt h1).hasFDerivWithinAt
  have hf_inj : InjOn f s := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv1 : v₁ ≠ 0 := fun h0 => hs0 (h0 ▸ hv₁)
    have hv2 : v₂ ≠ 0 := fun h0 => hs0 (h0 ▸ hv₂)
    dsimp [f] at h
    have hw' : -w ≠ 0 := neg_ne_zero.mpr hw
    field_simp at h
    exact neg_inj.mp h.symm
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf_deriv hf_inj g
  rw [hchg]
  refine setIntegral_congr_fun hs (fun v _ => ?_)
  rw [det_mul_complex_restrictScalars, abs_of_nonneg (sq_nonneg _), smul_eq_mul]
  rw [norm_div, norm_pow, div_pow, ← pow_mul]

lemma integrableOn_comp_neg_div_complex_iff {w : ℂ} (hw : w ≠ 0) {s : Set ℂ}
    (hs : MeasurableSet s) (hs0 : (0 : ℂ) ∉ s) (g : ℂ → ℝ) :
    IntegrableOn g ((fun v : ℂ => -w / v) '' s) volume ↔
      IntegrableOn (fun v => (‖w‖ ^ 2 / ‖v‖ ^ 4) * g (-w / v)) s volume := by
  let f : ℂ → ℂ := fun v => -w / v
  have hf_deriv : ∀ v ∈ s,
      HasFDerivWithinAt f ((ContinuousLinearMap.mul ℂ ℂ (w / v ^ 2)).restrictScalars ℝ) s v := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => hs0 (h ▸ hv)
    have h1 : HasDerivAt f (w / v ^ 2) v := by
      have h0 := (hasDerivAt_inv hv0).const_mul (-w)
      have hf_eq : f = fun y => -w * y⁻¹ := by ext x; simp [f, div_eq_mul_inv]
      rw [hf_eq]
      exact h0.congr_deriv (by rw [div_eq_mul_inv]; ring)
    exact (hasFDerivAt_mul_of_hasDerivAt h1).hasFDerivWithinAt
  have hf_inj : InjOn f s := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv1 : v₁ ≠ 0 := fun h0 => hs0 (h0 ▸ hv₁)
    have hv2 : v₂ ≠ 0 := fun h0 => hs0 (h0 ▸ hv₂)
    dsimp [f] at h
    have hw' : -w ≠ 0 := neg_ne_zero.mpr hw
    field_simp at h
    exact neg_inj.mp h.symm
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf_deriv hf_inj g]
  refine integrableOn_congr_fun (fun v _ => ?_) hs
  rw [det_mul_complex_restrictScalars, abs_of_nonneg (sq_nonneg _), smul_eq_mul]
  rw [norm_div, norm_pow, div_pow, ← pow_mul]

/-! ### Part 3: normalAction secantLaw -/

lemma secantForm_continuous : Continuous secantForm := by
  unfold secantForm
  have hr : Continuous (fun p : ℂ × ℂ =>
      ((Real.sqrt (‖p.1 * p.2‖ ^ 2 + ‖p.1 + p.2‖ ^ 2 + 1) : ℝ) : ℂ)) := by
    fun_prop
  have hr_ne : ∀ p : ℂ × ℂ,
      ((Real.sqrt (‖p.1 * p.2‖ ^ 2 + ‖p.1 + p.2‖ ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by
    intro p
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact (continuous_fst.mul continuous_snd).div hr hr_ne
  · exact continuous_pi (fun _ => ((continuous_fst.add continuous_snd).neg).div hr hr_ne)
  · exact continuous_const.div hr hr_ne

lemma secantForm_c_ne_zero (p : ℂ × ℂ) : (secantForm p).2.2 ≠ 0 := by
  unfold secantForm
  dsimp only
  exact div_ne_zero one_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

lemma secantForm_eval_ratio (p : ℂ × ℂ) (x : Fin 1 → ℂ) :
    -((secantForm p).1 + ∑ i, (secantForm p).2.1 i * x i) / (secantForm p).2.2 =
      (p.1 + p.2) * x 0 - p.1 * p.2 := by
  unfold secantForm
  dsimp only
  simp only [Fin.sum_univ_one]
  set r : ℂ := ((Real.sqrt (‖p.1 * p.2‖ ^ 2 + ‖p.1 + p.2‖ ^ 2 + 1) : ℝ) : ℂ)
  have hr : r ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  ring

lemma secant_hLHS_meas (φ : Chart 1 → ℝ) (hcont_φ : Continuous φ) :
    Measurable (fun L : AffineForm 1 =>
      if L.2.2 = 0 then 0 else
        ∫ x : Fin 1 → ℂ, φ (x, -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2) ∂volume) := by
  refine Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
    measurable_const ?_
  have hsm : StronglyMeasurable (fun p : AffineForm 1 × (Fin 1 → ℂ) =>
      φ (p.2, -(p.1.1 + p.1.2.1 0 * p.2 0) / p.1.2.2)) := by
    refine (hcont_φ.measurable.comp ?_).stronglyMeasurable
    refine Measurable.prodMk measurable_snd ?_
    refine Measurable.div ?_ (measurable_snd.comp (measurable_snd.comp measurable_fst))
    refine Measurable.neg ?_
    refine (measurable_fst.comp measurable_fst).add ?_
    exact ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
      ((measurable_pi_apply 0).comp measurable_snd)
  simpa only [Fin.sum_univ_one] using hsm.integral_prod_right.measurable

lemma secant_hint_prod (φ : Chart 1 → ℝ) (hcont_φ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable
      (Function.uncurry fun (z : ℂ) (p : ℂ × ℂ) => φ ((fun _ => z), (p.1 + p.2) * z - p.1 * p.2))
      (volume.prod (parameterLaw.prod parameterLaw)) := by
  haveI : IsProbabilityMeasure parameterLaw := isProbabilityMeasure_parameterLaw
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont_φ
  have hK_bdd : Bornology.IsBounded (tsupport φ) := hsupp.isCompact.isBounded
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : Chart 1)
  have hsupp_sub : ∀ q : ℂ × (ℂ × ℂ),
      φ ((fun _ => q.1), (q.2.1 + q.2.2) * q.1 - q.2.1 * q.2.2) ≠ 0 →
        q.1 ∈ closedBall (0 : ℂ) R := by
    intro q hq
    have hmem : ((fun _ : Fin 1 => q.1), (q.2.1 + q.2.2) * q.1 - q.2.1 * q.2.2) ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.mpr hq)
    have hball := hR hmem
    rw [mem_closedBall_zero_iff] at hball ⊢
    have h1 : ‖(fun _ : Fin 1 => q.1)‖ ≤ R := (le_max_left _ _).trans hball
    simpa using (norm_le_pi_norm (fun _ : Fin 1 => q.1) 0).trans h1
  have hg_int : Integrable
      (fun q : ℂ × (ℂ × ℂ) => (closedBall (0 : ℂ) R).indicator (fun _ => C) q.1)
      (volume.prod (parameterLaw.prod parameterLaw)) := by
    have h1 : Integrable (fun z : ℂ => (closedBall (0 : ℂ) R).indicator (fun _ => C) z) volume :=
      IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        measurableSet_closedBall
    have h2 : Integrable (fun _ : ℂ × ℂ => (1 : ℝ)) (parameterLaw.prod parameterLaw) :=
      integrable_const 1
    exact (h1.mul_prod h2).congr (Eventually.of_forall fun q => by simp)
  refine hg_int.mono' ?_ (Eventually.of_forall fun q => ?_)
  · refine (hcont_φ.comp ?_).aestronglyMeasurable
    exact Continuous.prodMk (continuous_pi fun _ => continuous_fst)
      (((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)).mul
        continuous_fst |>.sub
        ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)))
  · dsimp only [Function.uncurry]
    by_cases hq : φ ((fun _ => q.1), (q.2.1 + q.2.2) * q.1 - q.2.1 * q.2.2) = 0
    · rw [hq, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => (norm_nonneg (φ 0)).trans (hC 0)) _
    · rw [Set.indicator_of_mem (hsupp_sub q hq)]
      exact hC _

lemma normalAction_secantLaw (φ : Chart 1 → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (hsupp : HasCompactSupport φ) :
    normalAction secantLaw φ =
      ∫ p, φ ((fun _ => p.1), p.2 + p.1 ^ 2) ∂conicNormalMeasure := by
  haveI : IsProbabilityMeasure parameterLaw := isProbabilityMeasure_parameterLaw
  have hcont_φ : Continuous φ := hφ.continuous
  have hflat_cont : Continuous flattenedSample :=
    continuous_fst.prodMk
      ((((continuous_fst.comp continuous_snd).sub continuous_fst).neg).mul
        ((continuous_snd.comp continuous_snd).sub continuous_fst))
  have hsec_meas : AEMeasurable secantForm (parameterLaw.prod parameterLaw) :=
    secantForm_continuous.measurable.aemeasurable
  have hflat_meas : AEMeasurable flattenedSample spaceAndSamples :=
    hflat_cont.measurable.aemeasurable
  have hRHS_aesm : AEStronglyMeasurable
      (fun p : ℂ × ℂ => φ ((fun _ => p.1), p.2 + p.1 ^ 2)) conicNormalMeasure := by
    refine (hcont_φ.comp ?_).aestronglyMeasurable
    exact Continuous.prodMk (continuous_pi fun _ => continuous_fst)
      (continuous_snd.add (continuous_fst.pow 2))
  have h1 : normalAction secantLaw φ =
      ∫ p : ℂ × ℂ, (∫ z : ℂ, φ ((fun _ => z), (p.1 + p.2) * z - p.1 * p.2) ∂volume)
        ∂(parameterLaw.prod parameterLaw) := by
    unfold normalAction secantLaw
    rw [integral_map hsec_meas (secant_hLHS_meas φ hcont_φ).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [if_neg (secantForm_c_ne_zero p)]
    simp_rw [secantForm_eval_ratio]
    have hvp := volume_preserving_funUnique (Fin 1) ℂ
    rw [← hvp.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    have h0 : MeasurableEquiv.funUnique (Fin 1) ℂ x = x 0 := rfl
    rw [h0, hx]
  have hint_prod := secant_hint_prod φ hcont_φ hsupp
  have h2 : (∫ p : ℂ × ℂ, (∫ z : ℂ, φ ((fun _ => z), (p.1 + p.2) * z - p.1 * p.2) ∂volume)
        ∂(parameterLaw.prod parameterLaw)) =
      ∫ q : ℂ × (ℂ × ℂ), φ ((fun _ => q.1), (q.2.1 + q.2.2) * q.1 - q.2.1 * q.2.2)
        ∂spaceAndSamples := by
    unfold spaceAndSamples
    have hsw := integral_integral_swap hint_prod
    have hpr := integral_prod _ hint_prod
    exact hsw.symm.trans hpr.symm
  have h3 : (∫ q : ℂ × (ℂ × ℂ), φ ((fun _ => q.1), (q.2.1 + q.2.2) * q.1 - q.2.1 * q.2.2)
        ∂spaceAndSamples) =
      ∫ p, φ ((fun _ => p.1), p.2 + p.1 ^ 2) ∂conicNormalMeasure := by
    unfold conicNormalMeasure
    rw [integral_map hflat_meas hRHS_aesm]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    unfold flattenedSample
    dsimp only
    have heq : (q.2.1 + q.2.2) * q.1 - q.2.1 * q.2.2 = -(q.2.1 - q.1) * (q.2.2 - q.1) + q.1 ^ 2 := by ring
    rw [heq]
  exact h1.trans (h2.trans h3)

/-! ### Parts 4, 5, 6, 7: Conic densities, pushforward measures, asymptotics, and limit -/

lemma normalIntegrand_nonneg (z w u : ℂ) : 0 ≤ normalIntegrand z w u := by
  unfold normalIntegrand
  have h1 := parameterDensity_nonneg (z + u)
  have h2 := parameterDensity_nonneg (z - w / u)
  positivity

lemma measurable_normalIntegrand (z w : ℂ) : Measurable (normalIntegrand z w) := by
  unfold normalIntegrand
  refine ((measurable_parameterDensity.comp (measurable_const.add measurable_id)).mul
    (measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id)))).div
    (measurable_norm.pow_const 2)

lemma integrableOn_normalIntegrand_ge {z w : ℂ} {r : ℝ} (hr : 0 < r) :
    IntegrableOn (normalIntegrand z w) {u : ℂ | r ≤ ‖u‖} volume := by
  have hdom : IntegrableOn (fun u : ℂ => (Real.pi⁻¹ / r ^ 2) * parameterDensity (z + u))
      {u : ℂ | r ≤ ‖u‖} volume := by
    have hshift : Integrable (fun u : ℂ => parameterDensity (z + u)) volume :=
      integrable_parameterDensity.comp_add_left z
    exact (hshift.const_mul _).integrableOn
  refine hdom.mono' (measurable_normalIntegrand z w).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_le measurable_const measurable_norm) (fun u hu => ?_)
  change r ≤ ‖u‖ at hu
  rw [Real.norm_of_nonneg (normalIntegrand_nonneg z w u)]
  unfold normalIntegrand
  have h1 : parameterDensity (z - w / u) ≤ Real.pi⁻¹ := parameterDensity_le_inv_pi _
  have h2 : r ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h3 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h4 : 0 < ‖u‖ ^ 2 := lt_of_lt_of_le h3 h2
  calc parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2
      ≤ parameterDensity (z + u) * Real.pi⁻¹ / r ^ 2 := by
        gcongr
        · exact mul_nonneg (parameterDensity_nonneg _) (inv_nonneg.mpr Real.pi_pos.le)
        · exact parameterDensity_nonneg _
    _ = Real.pi⁻¹ / r ^ 2 * parameterDensity (z + u) := by ring

lemma integrable_normalIntegrand {z w : ℂ} (hw : w ≠ 0) :
    Integrable (normalIntegrand z w) volume := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let s1 : Set ℂ := {u : ℂ | ‖w‖ ≤ ‖u‖}
  let s2 : Set ℂ := {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < ‖w‖}
  have hs1 : IntegrableOn (normalIntegrand z w) s1 volume :=
    integrableOn_normalIntegrand_ge hw_pos
  have hs2 : IntegrableOn (normalIntegrand z w) s2 volume := by
    let t : Set ℂ := {v : ℂ | 1 < ‖v‖}
    have ht_meas : MeasurableSet t := measurableSet_lt measurable_const measurable_norm
    have ht0 : (0 : ℂ) ∉ t := by simp [t]
    have himg : (fun v : ℂ => -w / v) '' t = s2 := by
      ext u
      simp only [mem_image, t, s2, mem_setOf_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv0 : 0 < ‖v‖ := lt_trans zero_lt_one hv
        rw [norm_div, norm_neg]
        refine ⟨div_pos hw_pos hv0, (div_lt_iff₀ hv0).mpr ?_⟩
        nlinarith
      · rintro ⟨hu0, huw⟩
        refine ⟨-w / u, ?_, ?_⟩
        · rw [norm_div, norm_neg]
          exact (one_lt_div hu0).mpr huw
        · have hu_ne : u ≠ 0 := norm_pos_iff.mp hu0
          field_simp
    rw [← himg, integrableOn_comp_neg_div_complex_iff hw ht_meas ht0]
    have hcongr : ∀ v ∈ t,
        ‖w‖ ^ 2 / ‖v‖ ^ 4 * normalIntegrand z w (-w / v) =
          parameterDensity (z - w / v) * parameterDensity (z + v) / ‖v‖ ^ 2 := by
      intro v hv
      have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hv)
      unfold normalIntegrand
      have h1 : z + -w / v = z - w / v := by ring
      have h2 : z - w / (-w / v) = z + v := by field_simp; ring
      rw [h1, h2, norm_div, norm_neg]
      have hwn : ‖w‖ ≠ 0 := hw_pos.ne'
      have hvn : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv0).ne'
      field_simp
    rw [integrableOn_congr_fun hcongr ht_meas]
    have hdom : IntegrableOn (fun v : ℂ => Real.pi⁻¹ * parameterDensity (z + v)) t volume :=
      ((integrable_parameterDensity.comp_add_left z).const_mul _).integrableOn
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem ht_meas fun v hv => ?_)
    · exact (((measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id))).mul
        (measurable_parameterDensity.comp (measurable_const.add measurable_id))).div
        (measurable_norm.pow_const 2)).aestronglyMeasurable
    · change 1 < ‖v‖ at hv
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)) (sq_nonneg _))]
      have h1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith [le_of_lt hv]
      have h2 : parameterDensity (z - w / v) ≤ Real.pi⁻¹ := parameterDensity_le_inv_pi _
      calc parameterDensity (z - w / v) * parameterDensity (z + v) / ‖v‖ ^ 2
          ≤ Real.pi⁻¹ * parameterDensity (z + v) / 1 := by
            gcongr
            · exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (parameterDensity_nonneg _)
            · exact parameterDensity_nonneg _
        _ = Real.pi⁻¹ * parameterDensity (z + v) := div_one _
  have hunion : s1 ∪ s2 = ({(0 : ℂ)}ᶜ : Set ℂ) := by
    ext u
    simp only [s1, s2, mem_union, mem_setOf_eq, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact norm_pos_iff.mp (lt_of_lt_of_le hw_pos h)
      · exact norm_pos_iff.mp h
    · intro hu
      by_cases h : ‖w‖ ≤ ‖u‖
      · exact Or.inl h
      · exact Or.inr ⟨norm_pos_iff.mpr hu, not_le.mp h⟩
  have hcompl : IntegrableOn (normalIntegrand z w) ({(0 : ℂ)}ᶜ : Set ℂ) volume := by
    rw [← hunion]
    exact hs1.union hs2
  have hae : ({(0 : ℂ)}ᶜ : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
    exact ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
  rw [← integrableOn_univ]
  exact hcompl.congr_set_ae hae.symm

lemma integrable_tangentIntegrand {z w : ℂ} (hw : w ≠ 0) :
    Integrable (fun u : ℂ => ‖u - w / u‖ ^ 2 * normalIntegrand z w u) volume := by
  have h1 : Integrable (fun u : ℂ => parameterDensity (z + u) * parameterDensity (z - w / u)) volume := by
    have hdom : Integrable (fun u : ℂ => Real.pi⁻¹ * parameterDensity (z + u)) volume :=
      (integrable_parameterDensity.comp_add_left z).const_mul _
    refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((measurable_parameterDensity.comp (measurable_const.add measurable_id)).mul
        (measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _))]
      rw [mul_comm Real.pi⁻¹]
      exact mul_le_mul_of_nonneg_left (parameterDensity_le_inv_pi _) (parameterDensity_nonneg _)
  have h2 : Integrable (fun u : ℂ =>
      (‖w‖ ^ 2 / ‖u‖ ^ 4) * (parameterDensity (z + u) * parameterDensity (z - w / u))) volume := by
    have hae : ({(0 : ℂ)}ᶜ : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
      rw [ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← integrableOn_univ, integrableOn_congr_set_ae hae.symm]
    have himg : (fun v : ℂ => -w / v) '' ({(0 : ℂ)}ᶜ : Set ℂ) = ({(0 : ℂ)}ᶜ : Set ℂ) := by
      ext u
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact div_ne_zero (neg_ne_zero.mpr hw) hv
      · intro hu
        exact ⟨-w / u, div_ne_zero (neg_ne_zero.mpr hw) hu, by field_simp⟩
    have h1' : IntegrableOn (fun u : ℂ => parameterDensity (z + u) * parameterDensity (z - w / u))
        ((fun v : ℂ => -w / v) '' ({(0 : ℂ)}ᶜ : Set ℂ)) volume := by
      rw [himg]; exact h1.integrableOn
    rw [integrableOn_comp_neg_div_complex_iff hw (measurableSet_singleton 0).compl (by simp)] at h1'
    refine h1'.congr_fun (fun v hv => ?_) (measurableSet_singleton 0).compl
    have hv0 : v ≠ 0 := hv
    have ha : z + -w / v = z - w / v := by ring
    have hb : z - w / (-w / v) = z + v := by field_simp; ring
    dsimp only
    rw [ha, hb, mul_comm (parameterDensity (z - w / v))]
  have hdom := (h1.add h2).const_mul 2
  refine hdom.mono' ?_ ?_
  · exact (((measurable_id.sub (measurable_const.div measurable_id)).norm.pow_const 2).mul
      (measurable_normalIntegrand z w)).aestronglyMeasurable
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
    have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (normalIntegrand_nonneg z w u))]
    have htri : ‖u - w / u‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖w / u‖ ^ 2) := by
      have hle : ‖u - w / u‖ ≤ ‖u‖ + ‖w / u‖ := norm_sub_le u (w / u)
      nlinarith [sq_nonneg (‖u‖ - ‖w / u‖), norm_nonneg (u - w / u), norm_nonneg u, norm_nonneg (w / u)]
    unfold normalIntegrand
    have hmul : ‖u - w / u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2) ≤
        2 * (‖u‖ ^ 2 + ‖w / u‖ ^ 2) * (parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2) := by
      gcongr
      exact div_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)) (sq_nonneg _)
    refine hmul.trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [norm_div]
    field_simp

lemma map_flattenedSample_withDensity (g : ℂ × ℂ × ℂ → ℝ≥0∞) (hg : Measurable g) :
    Measure.map flattenedSample (spaceAndSamples.withDensity g) =
      volume.withDensity (fun p : ℂ × ℂ =>
        ∫⁻ u : ℂ, g (p.1, p.1 + u, p.1 - p.2 / u) *
          ENNReal.ofReal (normalIntegrand p.1 p.2 u)) := by
  haveI : IsProbabilityMeasure parameterLaw := isProbabilityMeasure_parameterLaw
  have hflat_meas : Measurable flattenedSample := by unfold flattenedSample; fun_prop
  ext S hS
  rw [Measure.map_apply hflat_meas hS, withDensity_apply _ (hflat_meas hS),
    withDensity_apply _ hS]
  unfold spaceAndSamples
  rw [← lintegral_indicator (hflat_meas hS), ← lintegral_indicator hS]
  rw [lintegral_prod]
  swap
  · exact (hg.indicator (hflat_meas hS)).aemeasurable
  have hinner : ∀ z : ℂ,
      (∫⁻ ab : ℂ × ℂ, (flattenedSample ⁻¹' S).indicator g (z, ab) ∂(parameterLaw.prod parameterLaw)) =
      ∫⁻ w : ℂ, S.indicator (fun p : ℂ × ℂ =>
        ∫⁻ u : ℂ, g (p.1, p.1 + u, p.1 - p.2 / u) *
          ENNReal.ofReal (normalIntegrand p.1 p.2 u)) (z, w) := by
    intro z
    rw [lintegral_prod]
    swap
    · exact ((hg.indicator (hflat_meas hS)).comp (measurable_const.prodMk measurable_id)).aemeasurable
    unfold parameterLaw
    have hstep1 : ∀ a : ℂ,
        (∫⁻ b : ℂ, (flattenedSample ⁻¹' S).indicator g (z, a, b)
          ∂(volume.withDensity (ENNReal.ofReal ∘ parameterDensity))) =
        ∫⁻ b : ℂ, (flattenedSample ⁻¹' S).indicator g (z, a, b) *
          ENNReal.ofReal (parameterDensity b) := by
      intro a
      rw [lintegral_withDensity_eq_lintegral_mul₀
        (show AEMeasurable (ENNReal.ofReal ∘ parameterDensity) volume from
          measurable_parameterDensity.ennreal_ofReal.aemeasurable)]
      · dsimp only [Pi.mul_apply, Function.comp_apply]
        simp_rw [mul_comm]
      · exact ((hg.indicator (hflat_meas hS)).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable
    simp_rw [hstep1]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (show AEMeasurable (ENNReal.ofReal ∘ parameterDensity) volume from
        measurable_parameterDensity.ennreal_ofReal.aemeasurable)]
    swap
    · refine (Measurable.lintegral_prod_right' (f := fun p : ℂ × ℂ =>
        (flattenedSample ⁻¹' S).indicator g (z, p.1, p.2) * ENNReal.ofReal (parameterDensity p.2)) ?_).aemeasurable
      exact ((hg.indicator (hflat_meas hS)).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_parameterDensity.comp measurable_snd).ennreal_ofReal)
    rw [← lintegral_add_left_eq_self _ z]
    have hstep2 : ∀ u : ℂ, u ≠ 0 →
        ENNReal.ofReal (parameterDensity (z + u)) *
          (∫⁻ b : ℂ, (flattenedSample ⁻¹' S).indicator g (z, z + u, b) *
            ENNReal.ofReal (parameterDensity b)) =
        ∫⁻ w : ℂ, S.indicator (fun p : ℂ × ℂ =>
          g (p.1, p.1 + u, p.1 - p.2 / u) * ENNReal.ofReal (normalIntegrand p.1 p.2 u)) (z, w) := by
      intro u hu
      have hchg := lintegral_comp_mul_sub_complex hu z (fun w : ℂ =>
        S.indicator (fun p : ℂ × ℂ => g (p.1, p.1 + u, p.1 - p.2 / u) *
          ENNReal.ofReal (parameterDensity (z - p.2 / u))) (z, w))
      have hmatch : ∀ b : ℂ,
          (flattenedSample ⁻¹' S).indicator g (z, z + u, b) *
            ENNReal.ofReal (parameterDensity b) =
          S.indicator (fun p : ℂ × ℂ => g (p.1, p.1 + u, p.1 - p.2 / u) *
            ENNReal.ofReal (parameterDensity (z - p.2 / u))) (z, -u * (b - z)) := by
        intro b
        have h1 : z - (-u * (b - z)) / u = b := by field_simp; ring
        have h2 : flattenedSample (z, z + u, b) = (z, -u * (b - z)) := by
          unfold flattenedSample; simp
        by_cases hm : (z, -u * (b - z)) ∈ S
        · have hm' : (z, z + u, b) ∈ flattenedSample ⁻¹' S := by
            rw [mem_preimage, h2]; exact hm
          rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, h1]
        · have hm' : (z, z + u, b) ∉ flattenedSample ⁻¹' S := by
            rw [mem_preimage, h2]; exact hm
          rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm, zero_mul]
      simp_rw [hmatch, hchg]
      rw [← mul_assoc, ← lintegral_const_mul']
      swap
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      refine lintegral_congr (fun w => ?_)
      by_cases hm : (z, w) ∈ S
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        unfold normalIntegrand
        dsimp only
        rw [div_eq_mul_inv (parameterDensity (z + u) * parameterDensity (z - w / u)),
          ENNReal.ofReal_mul (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)),
          ENNReal.ofReal_mul (parameterDensity_nonneg _)]
        ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    have hae_u : ∀ᵐ u ∂volume,
        ENNReal.ofReal (parameterDensity (z + u)) *
          (∫⁻ b : ℂ, (flattenedSample ⁻¹' S).indicator g (z, z + u, b) *
            ENNReal.ofReal (parameterDensity b)) =
        ∫⁻ w : ℂ, S.indicator (fun p : ℂ × ℂ =>
          g (p.1, p.1 + u, p.1 - p.2 / u) * ENNReal.ofReal (normalIntegrand p.1 p.2 u)) (z, w) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
      exact hstep2 u hu
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [lintegral_congr_ae hae_u, lintegral_lintegral_swap]
    · refine lintegral_congr (fun w => ?_)
      by_cases hm : (z, w) ∈ S
      · simp_rw [Set.indicator_of_mem hm]
      · simp_rw [Set.indicator_of_notMem hm, lintegral_zero]
    · have hmeas_all : Measurable (fun p : ℂ × ℂ =>
          S.indicator (fun q : ℂ × ℂ =>
            g (q.1, q.1 + p.1, q.1 - q.2 / p.1) * ENNReal.ofReal (normalIntegrand q.1 q.2 p.1))
            (z, p.2)) := by
        refine Measurable.indicator ?_ (hS.preimage (measurable_const.prodMk measurable_snd))
        refine (hg.comp ?_).mul ?_
        · exact measurable_const.prodMk
            ((measurable_const.add measurable_fst).prodMk
              (measurable_const.sub (measurable_snd.div measurable_fst)))
        · refine Measurable.ennreal_ofReal ?_
          unfold normalIntegrand
          refine ((measurable_parameterDensity.comp (measurable_const.add measurable_fst)).mul
            (measurable_parameterDensity.comp
              (measurable_const.sub (measurable_snd.div measurable_fst)))).div
            ((measurable_fst.norm).pow_const 2)
      exact hmeas_all.aemeasurable
  simp_rw [hinner]
  rw [← lintegral_prod, ← Measure.volume_eq_prod]
  refine (Measurable.indicator ?_ hS).aemeasurable
  refine Measurable.lintegral_prod_right ?_
  refine (hg.comp ?_).mul ?_
  · exact (measurable_fst.comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
        ((measurable_fst.comp measurable_fst).sub
          ((measurable_snd.comp measurable_fst).div measurable_snd)))
  · refine Measurable.ennreal_ofReal ?_
    unfold normalIntegrand
    refine ((measurable_parameterDensity.comp ((measurable_fst.comp measurable_fst).add measurable_snd)).mul
      (measurable_parameterDensity.comp
        ((measurable_fst.comp measurable_fst).sub
          ((measurable_snd.comp measurable_fst).div measurable_snd)))).div
      ((measurable_snd.norm).pow_const 2)

lemma conicNormalMeasure_eq :
    conicNormalMeasure =
      volume.withDensity (fun p => ENNReal.ofReal (conicNormalDensity p.1 p.2)) := by
  have h := map_flattenedSample_withDensity (fun _ => 1) measurable_const
  unfold conicNormalMeasure
  rw [← withDensity_one (μ := spaceAndSamples)]
  change Measure.map flattenedSample (spaceAndSamples.withDensity fun _ => 1) = _
  rw [h]
  refine withDensity_congr_ae ?_
  have hzero : volume {p : ℂ × ℂ | p.2 = 0} = 0 := by
    have : {p : ℂ × ℂ | p.2 = 0} = (univ : Set ℂ) ×ˢ ({0} : Set ℂ) := by ext p; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hzero] with p hp
  have hp2 : p.2 ≠ 0 := hp
  simp only [one_mul]
  unfold conicNormalDensity
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_normalIntegrand hp2)
    (Eventually.of_forall (normalIntegrand_nonneg p.1 p.2))).symm

lemma conicTangentMeasure_eq :
    conicTangentMeasure =
      volume.withDensity (fun p => ENNReal.ofReal (conicTangentDensity p.1 p.2)) := by
  have hg : Measurable (fun p : ℂ × ℂ × ℂ => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) := by
    fun_prop
  have h := map_flattenedSample_withDensity _ hg
  unfold conicTangentMeasure
  rw [h]
  refine withDensity_congr_ae ?_
  have hzero : volume {p : ℂ × ℂ | p.2 = 0} = 0 := by
    have : {p : ℂ × ℂ | p.2 = 0} = (univ : Set ℂ) ×ˢ ({0} : Set ℂ) := by ext p; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hzero] with p hp
  have hp2 : p.2 ≠ 0 := hp
  unfold conicTangentDensity
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_tangentIntegrand hp2)
    (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (normalIntegrand_nonneg p.1 p.2 u))]
  refine lintegral_congr (fun u => ?_)
  have heq : (p.1 + u) + (p.1 - p.2 / u) - 2 * p.1 = u - p.2 / u := by ring
  rw [heq, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]

lemma integral_annulus_polar {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ u in {u : ℂ | a ≤ ‖u‖ ∧ ‖u‖ ≤ b}, f ‖u‖ =
      2 * Real.pi * ∫ r in a..b, r * f r := by
  let S : Set ℂ := {u : ℂ | a ≤ ‖u‖ ∧ ‖u‖ ≤ b}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  rw [← integral_indicator hS, ← Complex.integral_comp_polarCoord_symm]
  simp only [polarCoord_target, smul_eq_mul]
  have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 * S.indicator (fun u => f ‖u‖) (Complex.polarCoord.symm p) =
        (Icc a b).indicator (fun r => r * f r) p.1 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    by_cases h : p.1 ∈ Icc a b
    · have hSmem : Complex.polarCoord.symm p ∈ S := by
        simp only [S, mem_setOf_eq, Complex.norm_polarCoord_symm, abs_of_pos hr]
        exact h
      rw [Set.indicator_of_mem hSmem, Set.indicator_of_mem h,
        Complex.norm_polarCoord_symm, abs_of_pos hr]
    · have hSmem : Complex.polarCoord.symm p ∉ S := by
        simp only [S, mem_setOf_eq, Complex.norm_polarCoord_symm, abs_of_pos hr]
        exact h
      rw [Set.indicator_of_notMem hSmem, Set.indicator_of_notMem h, mul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmul1 : (fun p : ℝ × ℝ => (Icc a b).indicator (fun r => r * f r) p.1) =
      fun p => (Icc a b).indicator (fun r => r * f r) p.1 * (1 : ℝ) := by ext; simp
  rw [hmul1, integral_prod_mul (f := fun r => (Icc a b).indicator (fun r => r * f r) r) (g := fun _ : ℝ => (1 : ℝ))]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [h2pi, mul_comm]
  congr 1
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_indicator measurableSet_Icc]
  have hsub : Ioi (0 : ℝ) ∩ Icc a b = Icc a b := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, and_iff_right_iff_imp]
    intro hr
    exact lt_of_lt_of_le ha hr.1
  rw [hsub]

lemma conicNormalDensity_asymp (z : ℂ) :
    ∃ C > 0, ∃ δ > 0, ∀ z' w : ℂ, ‖z' - z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
      |conicNormalDensity z' w - 2 * Real.pi * (parameterDensity z') ^ 2 *
        Real.log (1 / ‖w‖)| ≤ C := by
  refine ⟨2 * Real.pi⁻¹ + 8, by positivity, 1, zero_lt_one, ?_⟩
  intro z' w _ hw_pos hw_lt
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hint : Integrable (normalIntegrand z' w) volume := integrable_normalIntegrand hw_ne
  let A1 : Set ℂ := {u : ℂ | 1 < ‖u‖}
  let A2 : Set ℂ := {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < ‖w‖}
  let A3 : Set ℂ := {u : ℂ | ‖w‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hA1m : MeasurableSet A1 := measurableSet_lt measurable_const measurable_norm
  have hA2m : MeasurableSet A2 :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hA3m : MeasurableSet A3 :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hdisj12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun u h1 h2 => by
    change 1 < ‖u‖ at h1; change 0 < ‖u‖ ∧ ‖u‖ < ‖w‖ at h2; linarith
  have hdisj13 : Disjoint A1 A3 := Set.disjoint_left.mpr fun u h1 h3 => by
    change 1 < ‖u‖ at h1; change ‖w‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 at h3; linarith
  have hdisj23 : Disjoint A2 A3 := Set.disjoint_left.mpr fun u h2 h3 => by
    change 0 < ‖u‖ ∧ ‖u‖ < ‖w‖ at h2; change ‖w‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 at h3; linarith
  have hunion : A1 ∪ A2 ∪ A3 = ({(0 : ℂ)}ᶜ : Set ℂ) := by
    ext u
    simp only [A1, A2, A3, mem_union, mem_setOf_eq, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ((h | ⟨h, _⟩) | ⟨h, _⟩)
      · exact norm_pos_iff.mp (lt_trans zero_lt_one h)
      · exact norm_pos_iff.mp h
      · exact norm_pos_iff.mp (lt_of_lt_of_le hw_pos h)
    · intro hu
      have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
      by_cases h1 : 1 < ‖u‖
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ‖u‖ < ‖w‖
        · exact Or.inl (Or.inr ⟨hu0, h2⟩)
        · exact Or.inr ⟨not_lt.mp h2, not_lt.mp h1⟩
  have hsplit : conicNormalDensity z' w =
      (∫ u in A1, normalIntegrand z' w u) +
      (∫ u in A2, normalIntegrand z' w u) +
      (∫ u in A3, normalIntegrand z' w u) := by
    unfold conicNormalDensity
    have hae : ({(0 : ℂ)}ᶜ : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
      rw [ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← setIntegral_univ, ← setIntegral_congr_set hae, ← hunion,
      setIntegral_union (hdisj13.union_left hdisj23) hA3m
        (hint.integrableOn.union hint.integrableOn) hint.integrableOn,
      setIntegral_union hdisj12 hA2m hint.integrableOn hint.integrableOn]
  have hA1_bound : 0 ≤ ∫ u in A1, normalIntegrand z' w u ∧
      ∫ u in A1, normalIntegrand z' w u ≤ Real.pi⁻¹ := by
    refine ⟨setIntegral_nonneg hA1m fun u _ => normalIntegrand_nonneg z' w u, ?_⟩
    calc ∫ u in A1, normalIntegrand z' w u
        ≤ ∫ u in A1, Real.pi⁻¹ * parameterDensity (z' + u) := by
          refine setIntegral_mono_on hint.integrableOn
            ((integrable_parameterDensity.comp_add_left z').const_mul _).integrableOn hA1m ?_
          intro u hu
          change 1 < ‖u‖ at hu
          unfold normalIntegrand
          have h1 : 1 ≤ ‖u‖ ^ 2 := by nlinarith [le_of_lt hu]
          have h2 : parameterDensity (z' - w / u) ≤ Real.pi⁻¹ := parameterDensity_le_inv_pi _
          calc parameterDensity (z' + u) * parameterDensity (z' - w / u) / ‖u‖ ^ 2
              ≤ parameterDensity (z' + u) * Real.pi⁻¹ / 1 := by
                gcongr
                · exact mul_nonneg (parameterDensity_nonneg _) (inv_nonneg.mpr Real.pi_pos.le)
                · exact parameterDensity_nonneg _
            _ = Real.pi⁻¹ * parameterDensity (z' + u) := by ring
      _ ≤ ∫ u : ℂ, Real.pi⁻¹ * parameterDensity (z' + u) := by
          refine setIntegral_le_integral
            ((integrable_parameterDensity.comp_add_left z').const_mul _)
            (Eventually.of_forall fun u => mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (parameterDensity_nonneg _))
      _ = Real.pi⁻¹ := by
          rw [integral_const_mul, integral_add_left_eq_self, integral_parameterDensity, mul_one]
  have hA2_bound : 0 ≤ ∫ u in A2, normalIntegrand z' w u ∧
      ∫ u in A2, normalIntegrand z' w u ≤ Real.pi⁻¹ := by
    refine ⟨setIntegral_nonneg hA2m fun u _ => normalIntegrand_nonneg z' w u, ?_⟩
    have himg : (fun v : ℂ => -w / v) '' A1 = A2 := by
      ext u
      simp only [mem_image, A1, A2, mem_setOf_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv0 : 0 < ‖v‖ := lt_trans zero_lt_one hv
        rw [norm_div, norm_neg]
        exact ⟨div_pos hw_pos hv0, (div_lt_iff₀ hv0).mpr (by nlinarith)⟩
      · rintro ⟨hu0, huw⟩
        refine ⟨-w / u, ?_, ?_⟩
        · rw [norm_div, norm_neg]; exact (one_lt_div hu0).mpr huw
        · have hu_ne : u ≠ 0 := norm_pos_iff.mp hu0; field_simp
    have hA10 : (0 : ℂ) ∉ A1 := by simp [A1]
    rw [← himg, integral_comp_neg_div_complex hw_ne hA1m hA10]
    have hcongr : ∀ v ∈ A1,
        ‖w‖ ^ 2 / ‖v‖ ^ 4 * normalIntegrand z' w (-w / v) =
          parameterDensity (z' - w / v) * parameterDensity (z' + v) / ‖v‖ ^ 2 := by
      intro v hv
      have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hv)
      unfold normalIntegrand
      have h1 : z' + -w / v = z' - w / v := by ring
      have h2 : z' - w / (-w / v) = z' + v := by field_simp; ring
      rw [h1, h2, norm_div, norm_neg]
      have hwn : ‖w‖ ≠ 0 := hw_pos.ne'
      have hvn : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv0).ne'
      field_simp
    rw [setIntegral_congr_fun hA1m hcongr]
    have hint_v : IntegrableOn (fun v : ℂ =>
        parameterDensity (z' - w / v) * parameterDensity (z' + v) / ‖v‖ ^ 2) A1 volume := by
      have hdom := ((integrable_parameterDensity.comp_add_left z').const_mul Real.pi⁻¹).integrableOn (s := A1)
      refine hdom.mono' ?_ (ae_restrict_of_forall_mem hA1m fun v hv => ?_)
      · exact (((measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id))).mul
          (measurable_parameterDensity.comp (measurable_const.add measurable_id))).div
          (measurable_norm.pow_const 2)).aestronglyMeasurable
      · change 1 < ‖v‖ at hv
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)) (sq_nonneg _))]
        have h1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith [le_of_lt hv]
        have h2 : parameterDensity (z' - w / v) ≤ Real.pi⁻¹ := parameterDensity_le_inv_pi _
        calc parameterDensity (z' - w / v) * parameterDensity (z' + v) / ‖v‖ ^ 2
            ≤ Real.pi⁻¹ * parameterDensity (z' + v) / 1 := by
              gcongr
              · exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (parameterDensity_nonneg _)
              · exact parameterDensity_nonneg _
          _ = Real.pi⁻¹ * parameterDensity (z' + v) := div_one _
    calc ∫ v in A1, parameterDensity (z' - w / v) * parameterDensity (z' + v) / ‖v‖ ^ 2
        ≤ ∫ v in A1, Real.pi⁻¹ * parameterDensity (z' + v) := by
          refine setIntegral_mono_on hint_v
            ((integrable_parameterDensity.comp_add_left z').const_mul _).integrableOn hA1m ?_
          intro v hv
          change 1 < ‖v‖ at hv
          have h1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith [le_of_lt hv]
          have h2 : parameterDensity (z' - w / v) ≤ Real.pi⁻¹ := parameterDensity_le_inv_pi _
          calc parameterDensity (z' - w / v) * parameterDensity (z' + v) / ‖v‖ ^ 2
              ≤ Real.pi⁻¹ * parameterDensity (z' + v) / 1 := by
                gcongr
                · exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (parameterDensity_nonneg _)
                · exact parameterDensity_nonneg _
            _ = Real.pi⁻¹ * parameterDensity (z' + v) := div_one _
      _ ≤ ∫ v : ℂ, Real.pi⁻¹ * parameterDensity (z' + v) := by
          refine setIntegral_le_integral
            ((integrable_parameterDensity.comp_add_left z').const_mul _)
            (Eventually.of_forall fun v => mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (parameterDensity_nonneg _))
      _ = Real.pi⁻¹ := by
          rw [integral_const_mul, integral_add_left_eq_self, integral_parameterDensity, mul_one]
  have hmain_int : ∫ u in A3, (parameterDensity z') ^ 2 / ‖u‖ ^ 2 =
      2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖) := by
    have hpol := integral_annulus_polar hw_pos hw_lt.le (fun r : ℝ => (parameterDensity z') ^ 2 / r ^ 2)
    rw [hpol]
    have h1 : ∫ r in ‖w‖..1, r * ((parameterDensity z') ^ 2 / r ^ 2) =
        (parameterDensity z') ^ 2 * ∫ r in ‖w‖..1, r⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [uIcc_of_le hw_lt.le] at hr
      have hr0 : r ≠ 0 := (lt_of_lt_of_le hw_pos hr.1).ne'
      field_simp
    rw [h1, integral_inv_of_pos hw_pos zero_lt_one, Real.log_div one_ne_zero hw_pos.ne', Real.log_one]
    ring
  have hA3_err : |(∫ u in A3, normalIntegrand z' w u) -
      2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖)| ≤ 8 := by
    have hA3_fin : volume A3 < ⊤ := by
      refine lt_of_le_of_lt (measure_mono (t := closedBall (0 : ℂ) 1) ?_) measure_closedBall_lt_top
      intro u hu
      exact mem_closedBall_zero_iff.mpr hu.2
    have hmain_integrable : IntegrableOn (fun u : ℂ => (parameterDensity z') ^ 2 / ‖u‖ ^ 2) A3 volume := by
      have hdom : IntegrableOn (fun _ : ℂ => (parameterDensity z') ^ 2 / ‖w‖ ^ 2) A3 volume :=
        integrableOn_const (hs := hA3_fin.ne)
      refine hdom.mono' (measurable_const.div (measurable_norm.pow_const 2)).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem hA3m (fun u hu => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hu.1
    rw [← hmain_int, ← integral_sub hint.integrableOn hmain_integrable]
    have hdom_fn : IntegrableOn (fun u : ℂ => (2 / Real.pi) * (1 / ‖u‖ + ‖w‖ / ‖u‖ ^ 3)) A3 volume := by
      have hdom : IntegrableOn (fun _ : ℂ => (2 / Real.pi) * (1 / ‖w‖ + ‖w‖ / ‖w‖ ^ 3)) A3 volume :=
        integrableOn_const (hs := hA3_fin.ne)
      refine hdom.mono' ?_ (ae_restrict_of_forall_mem hA3m fun u hu => ?_)
      · exact (measurable_const.mul ((measurable_const.div measurable_norm).add
          (measurable_const.div (measurable_norm.pow_const 3)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        · exact hu.1
        · exact hu.1
    calc |∫ u in A3, (normalIntegrand z' w u - (parameterDensity z') ^ 2 / ‖u‖ ^ 2)|
        ≤ ∫ u in A3, |normalIntegrand z' w u - (parameterDensity z') ^ 2 / ‖u‖ ^ 2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in A3, (2 / Real.pi) * (1 / ‖u‖ + ‖w‖ / ‖u‖ ^ 3) := by
          refine setIntegral_mono_on (hint.integrableOn.sub hmain_integrable).abs hdom_fn hA3m ?_
          intro u hu
          have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hw_pos hu.1
          unfold normalIntegrand
          rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
          have hlip :
              |parameterDensity (z' + u) * parameterDensity (z' - w / u) - (parameterDensity z') ^ 2| ≤
                (2 / Real.pi) * (‖u‖ + ‖w‖ / ‖u‖) := by
            have hdecomp :
                parameterDensity (z' + u) * parameterDensity (z' - w / u) - (parameterDensity z') ^ 2 =
                  (parameterDensity (z' + u) - parameterDensity z') * parameterDensity (z' - w / u) +
                  parameterDensity z' * (parameterDensity (z' - w / u) - parameterDensity z') := by ring
            rw [hdecomp]
            have h1 := parameterDensity_lipschitz (z' + u) z'
            have h2 := parameterDensity_lipschitz (z' - w / u) z'
            have h1' : ‖z' + u - z'‖ = ‖u‖ := by simp
            have h2' : ‖z' - w / u - z'‖ = ‖w‖ / ‖u‖ := by simp [norm_div]
            rw [h1'] at h1
            rw [h2'] at h2
            have h3 := parameterDensity_le_inv_pi (z' - w / u)
            have h4 := parameterDensity_le_inv_pi z'
            have h5 := parameterDensity_nonneg (z' - w / u)
            have h6 := parameterDensity_nonneg z'
            calc |(parameterDensity (z' + u) - parameterDensity z') * parameterDensity (z' - w / u) +
                    parameterDensity z' * (parameterDensity (z' - w / u) - parameterDensity z')|
                ≤ |(parameterDensity (z' + u) - parameterDensity z') * parameterDensity (z' - w / u)| +
                  |parameterDensity z' * (parameterDensity (z' - w / u) - parameterDensity z')| :=
                    abs_add_le _ _
              _ = |parameterDensity (z' + u) - parameterDensity z'| * parameterDensity (z' - w / u) +
                  parameterDensity z' * |parameterDensity (z' - w / u) - parameterDensity z'| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg h5, abs_of_nonneg h6]
              _ ≤ (2 * ‖u‖) * Real.pi⁻¹ + Real.pi⁻¹ * (2 * (‖w‖ / ‖u‖)) := by
                    gcongr
              _ = (2 / Real.pi) * (‖u‖ + ‖w‖ / ‖u‖) := by ring
          calc |parameterDensity (z' + u) * parameterDensity (z' - w / u) - (parameterDensity z') ^ 2| / ‖u‖ ^ 2
              ≤ (2 / Real.pi) * (‖u‖ + ‖w‖ / ‖u‖) / ‖u‖ ^ 2 := by gcongr
            _ = (2 / Real.pi) * (1 / ‖u‖ + ‖w‖ / ‖u‖ ^ 3) := by
                have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
                field_simp
      _ = 2 * Real.pi * ∫ r in ‖w‖..1, r * ((2 / Real.pi) * (1 / r + ‖w‖ / r ^ 3)) :=
          integral_annulus_polar hw_pos hw_lt.le (fun r => (2 / Real.pi) * (1 / r + ‖w‖ / r ^ 3))
      _ = 4 * (2 * (1 - ‖w‖)) := by
          have heq : ∫ r in ‖w‖..1, r * ((2 / Real.pi) * (1 / r + ‖w‖ / r ^ 3)) =
              (2 / Real.pi) * ∫ r in ‖w‖..1, (1 + ‖w‖ * r ^ (-2 : ℤ)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr (fun r hr => ?_)
            rw [uIcc_of_le hw_lt.le] at hr
            have hr0 : r ≠ 0 := (lt_of_lt_of_le hw_pos hr.1).ne'
            rw [zpow_neg, zpow_two]
            field_simp
          rw [heq]
          have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume ‖w‖ 1 :=
            intervalIntegrable_const
          have hint2 : IntervalIntegrable (fun r : ℝ => ‖w‖ * r ^ (-2 : ℤ)) volume ‖w‖ 1 := by
            refine (ContinuousOn.const_mul (ContinuousOn.zpow₀ continuousOn_id (-2) ?_) ‖w‖).intervalIntegrable
            intro r hr
            rw [uIcc_of_le hw_lt.le] at hr
            exact Or.inl (lt_of_lt_of_le hw_pos hr.1).ne'
          rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul, integral_zpow]
          · norm_num
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hwn : ‖w‖ ≠ 0 := hw_pos.ne'
            field_simp
            ring
          · exact Or.inr ⟨by norm_num, fun h0 => by rw [uIcc_of_le hw_lt.le] at h0; linarith [h0.1]⟩
      _ ≤ 8 := by linarith
  rw [hsplit]
  have hdiff :
      (∫ u in A1, normalIntegrand z' w u) + (∫ u in A2, normalIntegrand z' w u) +
        (∫ u in A3, normalIntegrand z' w u) -
        2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖) =
      (∫ u in A1, normalIntegrand z' w u) + (∫ u in A2, normalIntegrand z' w u) +
        ((∫ u in A3, normalIntegrand z' w u) -
          2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖)) := by ring
  rw [hdiff]
  calc |(∫ u in A1, normalIntegrand z' w u) + (∫ u in A2, normalIntegrand z' w u) +
          ((∫ u in A3, normalIntegrand z' w u) -
            2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖))|
      ≤ |(∫ u in A1, normalIntegrand z' w u) + (∫ u in A2, normalIntegrand z' w u)| +
        |(∫ u in A3, normalIntegrand z' w u) -
          2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖)| := abs_add_le _ _
    _ ≤ (Real.pi⁻¹ + Real.pi⁻¹) + 8 := by
        gcongr
        rw [abs_of_nonneg (add_nonneg hA1_bound.1 hA2_bound.1)]
        linarith [hA1_bound.2, hA2_bound.2]
    _ = 2 * Real.pi⁻¹ + 8 := by ring

lemma conicTangentDensity_tendsto (z : ℂ) :
    Tendsto (conicTangentDensity z) (𝓝[≠] (0 : ℂ)) (𝓝 (2 * parameterDensity z)) := by
  let I1 : ℂ → ℝ := fun w => ∫ u : ℂ, parameterDensity (z + u) * parameterDensity (z - w / u)
  let I3 : ℂ → ℝ := fun w =>
    ∫ u : ℂ, ((u * starRingEnd ℂ (w / u)).re / ‖u‖ ^ 2) *
      (parameterDensity (z + u) * parameterDensity (z - w / u))
  have hI1_int : ∀ w : ℂ,
      Integrable (fun u : ℂ => parameterDensity (z + u) * parameterDensity (z - w / u)) volume := by
    intro w
    have hdom := (integrable_parameterDensity.comp_add_left z).const_mul Real.pi⁻¹
    refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((measurable_parameterDensity.comp (measurable_const.add measurable_id)).mul
        (measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)),
        mul_comm Real.pi⁻¹]
      exact mul_le_mul_of_nonneg_left (parameterDensity_le_inv_pi _) (parameterDensity_nonneg _)
  have hI1_tend : Tendsto I1 (𝓝[≠] (0 : ℂ)) (𝓝 (parameterDensity z)) := by
    have hlim : ∫ u : ℂ, parameterDensity (z + u) * parameterDensity z = parameterDensity z := by
      rw [integral_mul_const, integral_add_left_eq_self, integral_parameterDensity, one_mul]
    rw [← hlim]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℂ => Real.pi⁻¹ * parameterDensity (z + u)) ?_ ?_
      ((integrable_parameterDensity.comp_add_left z).const_mul Real.pi⁻¹) ?_
    · exact Eventually.of_forall fun w => (hI1_int w).aestronglyMeasurable
    · refine Eventually.of_forall fun w => Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)),
        mul_comm Real.pi⁻¹]
      exact mul_le_mul_of_nonneg_left (parameterDensity_le_inv_pi _) (parameterDensity_nonneg _)
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
      have hdiv : Tendsto (fun w : ℂ => z - w / u) (𝓝[≠] (0 : ℂ)) (𝓝 (z - 0 / u)) := by
        refine (tendsto_const_nhds.sub (tendsto_id.div_const u)).mono_left nhdsWithin_le_nhds
      rw [zero_div, sub_zero] at hdiv
      exact tendsto_const_nhds.mul (continuous_parameterDensity.continuousAt.tendsto.comp hdiv)
  have hI3_tend : Tendsto I3 (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    obtain ⟨C, hC, δ, hδ, hbound⟩ := conicNormalDensity_asymp z
    have hmaj : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        ‖I3 w‖ ≤ C * ‖w‖ + 2 * Real.pi * (parameterDensity z) ^ 2 * (-(‖w‖ * Real.log ‖w‖)) := by
      have hmem : {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < δ} ∈ 𝓝[≠] (0 : ℂ) :=
        Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hδ))
          (fun w ⟨hw1, hw2⟩ => ⟨norm_pos_iff.mpr hw1, by simpa [Metric.mem_ball] using hw2⟩)
      filter_upwards [hmem] with w ⟨hw_pos, hw_lt⟩
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      have hle1 : ‖I3 w‖ ≤ ‖w‖ * conicNormalDensity z w := by
        unfold I3 conicNormalDensity
        rw [← integral_const_mul]
        calc ‖∫ u : ℂ, (u * starRingEnd ℂ (w / u)).re / ‖u‖ ^ 2 *
                (parameterDensity (z + u) * parameterDensity (z - w / u))‖
            ≤ ∫ u : ℂ, ‖(u * starRingEnd ℂ (w / u)).re / ‖u‖ ^ 2 *
                (parameterDensity (z + u) * parameterDensity (z - w / u))‖ :=
                  norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℂ, ‖w‖ * normalIntegrand z w u := by
              refine integral_mono_ae ?_ ((integrable_normalIntegrand (z := z) hw_ne).const_mul ‖w‖) ?_
              · refine ((integrable_normalIntegrand (z := z) hw_ne).const_mul ‖w‖).norm.mono' ?_ ?_
                · exact ((((measurable_id.mul (Complex.continuous_conj.measurable.comp
                    (measurable_const.div measurable_id))) |> Complex.continuous_re.measurable.comp).div
                    (measurable_norm.pow_const 2)).mul
                    ((measurable_parameterDensity.comp (measurable_const.add measurable_id)).mul
                      (measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id))))).norm.aestronglyMeasurable
                · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
                  rw [norm_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (normalIntegrand_nonneg z w u))]
                  rw [norm_mul, norm_div, Real.norm_of_nonneg (sq_nonneg ‖u‖),
                    Real.norm_of_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _))]
                  have hre : ‖(u * starRingEnd ℂ (w / u)).re‖ ≤ ‖w‖ := by
                    calc ‖(u * starRingEnd ℂ (w / u)).re‖
                        ≤ ‖u * starRingEnd ℂ (w / u)‖ := Complex.abs_re_le_norm _
                      _ = ‖u‖ * (‖w‖ / ‖u‖) := by rw [norm_mul, Complex.norm_conj, norm_div]
                      _ = ‖w‖ := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)
                  unfold normalIntegrand
                  have : ‖(u * starRingEnd ℂ (w / u)).re‖ / ‖u‖ ^ 2 *
                      (parameterDensity (z + u) * parameterDensity (z - w / u)) ≤
                      ‖w‖ / ‖u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u)) := by
                    gcongr
                    exact mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)
                  linarith [show ‖w‖ / ‖u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u)) =
                    ‖w‖ * (parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2) by ring]
              · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
                rw [norm_mul, norm_div, Real.norm_of_nonneg (sq_nonneg ‖u‖),
                  Real.norm_of_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _))]
                have hre : ‖(u * starRingEnd ℂ (w / u)).re‖ ≤ ‖w‖ := by
                  calc ‖(u * starRingEnd ℂ (w / u)).re‖
                      ≤ ‖u * starRingEnd ℂ (w / u)‖ := Complex.abs_re_le_norm _
                    _ = ‖u‖ * (‖w‖ / ‖u‖) := by rw [norm_mul, Complex.norm_conj, norm_div]
                    _ = ‖w‖ := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)
                unfold normalIntegrand
                have : ‖(u * starRingEnd ℂ (w / u)).re‖ / ‖u‖ ^ 2 *
                    (parameterDensity (z + u) * parameterDensity (z - w / u)) ≤
                    ‖w‖ / ‖u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u)) := by
                  gcongr
                  exact mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)
                linarith [show ‖w‖ / ‖u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u)) =
                  ‖w‖ * (parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2) by ring]
      have hb := hbound z w (by simpa using hδ) hw_pos hw_lt
      have hcd : conicNormalDensity z w ≤
          C + 2 * Real.pi * (parameterDensity z) ^ 2 * (-Real.log ‖w‖) := by
        have h1 := (abs_le.mp hb).2
        rw [one_div, Real.log_inv] at h1
        linarith
      calc ‖I3 w‖ ≤ ‖w‖ * conicNormalDensity z w := hle1
        _ ≤ ‖w‖ * (C + 2 * Real.pi * (parameterDensity z) ^ 2 * (-Real.log ‖w‖)) :=
            mul_le_mul_of_nonneg_left hcd (norm_nonneg w)
        _ = C * ‖w‖ + 2 * Real.pi * (parameterDensity z) ^ 2 * (-(‖w‖ * Real.log ‖w‖)) := by ring
    refine squeeze_zero_norm' hmaj ?_
    have h1 : Tendsto (fun w : ℂ => C * ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have : Tendsto (fun w : ℂ => C * ‖w‖) (𝓝 (0 : ℂ)) (𝓝 (C * ‖(0 : ℂ)‖)) :=
        tendsto_const_nhds.mul continuous_norm.continuousAt.tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w : ℂ => -(‖w‖ * Real.log ‖w‖)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => -(‖w‖ * Real.log ‖w‖)) :=
        (Real.continuous_mul_log.comp continuous_norm).neg
      have := hc.continuousAt (x := (0 : ℂ))
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.add (tendsto_const_nhds.mul h2)
  have hdecomp : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      conicTangentDensity z w = 2 * I1 w - 2 * I3 w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ne : w ≠ 0 := hw
    have hI2_eq :
        (∫ u : ℂ, (‖w‖ ^ 2 / ‖u‖ ^ 4) * (parameterDensity (z + u) * parameterDensity (z - w / u))) =
          I1 w := by
      have hae : ({(0 : ℂ)}ᶜ : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
        exact ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
      unfold I1
      symm
      rw [← setIntegral_univ, ← setIntegral_congr_set hae]
      have himg : (fun v : ℂ => -w / v) '' ({(0 : ℂ)}ᶜ : Set ℂ) = ({(0 : ℂ)}ᶜ : Set ℂ) := by
        ext u
        simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact div_ne_zero (neg_ne_zero.mpr hw_ne) hv
        · intro hu; exact ⟨-w / u, div_ne_zero (neg_ne_zero.mpr hw_ne) hu, by field_simp⟩
      rw [← himg, integral_comp_neg_div_complex hw_ne (measurableSet_singleton 0).compl (by simp)]
      symm
      rw [← setIntegral_univ, ← setIntegral_congr_set hae]
      refine setIntegral_congr_fun (measurableSet_singleton 0).compl (fun v hv => ?_)
      have hv0 : v ≠ 0 := hv
      have ha : z + -w / v = z - w / v := by ring
      have hb : z - w / (-w / v) = z + v := by field_simp; ring
      rw [ha, hb, mul_comm (parameterDensity (z - w / v))]
    have hI2_int : Integrable (fun u : ℂ =>
        (‖w‖ ^ 2 / ‖u‖ ^ 4) * (parameterDensity (z + u) * parameterDensity (z - w / u))) volume := by
      have hae : ({(0 : ℂ)}ᶜ : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
        exact ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
      rw [← integrableOn_univ, integrableOn_congr_set_ae hae.symm]
      have himg : (fun v : ℂ => -w / v) '' ({(0 : ℂ)}ᶜ : Set ℂ) = ({(0 : ℂ)}ᶜ : Set ℂ) := by
        ext u
        simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact div_ne_zero (neg_ne_zero.mpr hw_ne) hv
        · intro hu; exact ⟨-w / u, div_ne_zero (neg_ne_zero.mpr hw_ne) hu, by field_simp⟩
      have h1' : IntegrableOn (fun u : ℂ => parameterDensity (z + u) * parameterDensity (z - w / u))
          ((fun v : ℂ => -w / v) '' ({(0 : ℂ)}ᶜ : Set ℂ)) volume := by
        rw [himg]; exact (hI1_int w).integrableOn
      rw [integrableOn_comp_neg_div_complex_iff hw_ne (measurableSet_singleton 0).compl (by simp)] at h1'
      refine h1'.congr_fun (fun v hv => ?_) (measurableSet_singleton 0).compl
      have hv0 : v ≠ 0 := hv
      have ha : z + -w / v = z - w / v := by ring
      have hb : z - w / (-w / v) = z + v := by field_simp; ring
      dsimp only
      rw [ha, hb, mul_comm (parameterDensity (z - w / v))]
    have hI3_int : Integrable (fun u : ℂ =>
        ((u * starRingEnd ℂ (w / u)).re / ‖u‖ ^ 2) *
          (parameterDensity (z + u) * parameterDensity (z - w / u))) volume := by
      refine ((integrable_normalIntegrand (z := z) hw_ne).const_mul ‖w‖).mono' ?_ ?_
      · exact ((((measurable_id.mul (Complex.continuous_conj.measurable.comp
          (measurable_const.div measurable_id))) |> Complex.continuous_re.measurable.comp).div
          (measurable_norm.pow_const 2)).mul
          ((measurable_parameterDensity.comp (measurable_const.add measurable_id)).mul
            (measurable_parameterDensity.comp (measurable_const.sub (measurable_const.div measurable_id))))).aestronglyMeasurable
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
        rw [norm_mul, norm_div, Real.norm_of_nonneg (sq_nonneg ‖u‖),
          Real.norm_of_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _))]
        have hre : ‖(u * starRingEnd ℂ (w / u)).re‖ ≤ ‖w‖ := by
          calc ‖(u * starRingEnd ℂ (w / u)).re‖
              ≤ ‖u * starRingEnd ℂ (w / u)‖ := Complex.abs_re_le_norm _
            _ = ‖u‖ * (‖w‖ / ‖u‖) := by rw [norm_mul, Complex.norm_conj, norm_div]
            _ = ‖w‖ := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)
        unfold normalIntegrand
        have : ‖(u * starRingEnd ℂ (w / u)).re‖ / ‖u‖ ^ 2 *
            (parameterDensity (z + u) * parameterDensity (z - w / u)) ≤
            ‖w‖ / ‖u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u)) := by
          gcongr
          exact mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)
        linarith [show ‖w‖ / ‖u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u)) =
          ‖w‖ * (parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2) by ring]
    unfold conicTangentDensity
    have hpt : ∀ᵐ u ∂volume,
        ‖u - w / u‖ ^ 2 * normalIntegrand z w u =
          parameterDensity (z + u) * parameterDensity (z - w / u) +
          (‖w‖ ^ 2 / ‖u‖ ^ 4) * (parameterDensity (z + u) * parameterDensity (z - w / u)) -
          2 * (((u * starRingEnd ℂ (w / u)).re / ‖u‖ ^ 2) *
            (parameterDensity (z + u) * parameterDensity (z - w / u))) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with u hu
      have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hsq : ‖u - w / u‖ ^ 2 =
          ‖u‖ ^ 2 + ‖w‖ ^ 2 / ‖u‖ ^ 2 - 2 * (u * starRingEnd ℂ (w / u)).re := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
        have h1 : Complex.normSq (w / u) = Complex.normSq w / Complex.normSq u := map_div₀ Complex.normSq w u
        rw [h1]
      unfold normalIntegrand
      rw [hsq]
      field_simp
    have h12 : Integrable (fun u : ℂ =>
        parameterDensity (z + u) * parameterDensity (z - w / u) +
        (‖w‖ ^ 2 / ‖u‖ ^ 4) * (parameterDensity (z + u) * parameterDensity (z - w / u))) volume :=
      (hI1_int w).add hI2_int
    rw [integral_congr_ae hpt, integral_sub h12 (hI3_int.const_mul 2),
      integral_add (hI1_int w) hI2_int, integral_const_mul, hI2_eq]
    dsimp only [I1, I3]
    ring
  have hlim : Tendsto (fun w => 2 * I1 w - 2 * I3 w) (𝓝[≠] (0 : ℂ))
      (𝓝 (2 * parameterDensity z - 2 * 0)) :=
    (tendsto_const_nhds.mul hI1_tend).sub (tendsto_const_nhds.mul hI3_tend)
  rw [mul_zero, sub_zero] at hlim
  exact hlim.congr' (hdecomp.mono fun _ h => h.symm)

/-! ### Part 1: General logPotential, uniform local integrability, and 2D Laplacian -/

lemma integrableOn_abs_log_norm_closedBall (M : ℝ) :
    IntegrableOn (fun w : ℂ => |Real.log ‖w‖|) (closedBall (0 : ℂ) M) volume := by
  by_cases hM : M ≤ 0
  · have hsub : closedBall (0 : ℂ) M ⊆ {0} := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw
      exact norm_eq_zero.mp (le_antisymm (hw.trans hM) (norm_nonneg w))
    have h0 : volume (closedBall (0 : ℂ) M) = 0 :=
      measure_mono_null hsub (measure_singleton 0)
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0]
    exact integrable_zero_measure
  · push_neg at hM
    have h1 : (∫⁻ w in closedBall (0 : ℂ) M, ENNReal.ofReal |Real.log ‖w‖|) < ⊤ := by
      rw [← lintegral_indicator measurableSet_closedBall, ← Complex.lintegral_comp_polarCoord_symm]
      simp only [polarCoord_target, smul_eq_mul]
      have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * (closedBall (0 : ℂ) M).indicator
            (fun w => ENNReal.ofReal |Real.log ‖w‖|) (Complex.polarCoord.symm p) =
          (Ioc 0 M).indicator (fun r => ENNReal.ofReal |r * Real.log r|) p.1 := by
        intro p hp
        have hr : 0 < p.1 := hp.1
        by_cases h : p.1 ≤ M
        · have h1 : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) M := by
            rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact h
          have hmem : p.1 ∈ Ioc 0 M := ⟨hr, h⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem hmem,
            Complex.norm_polarCoord_symm, abs_of_pos hr,
            ← ENNReal.ofReal_mul hr.le, abs_mul, abs_of_pos hr]
        · have h1 : Complex.polarCoord.symm p ∉ closedBall (0 : ℂ) M := by
            rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun hm => h hm.2), mul_zero]
      rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      swap
      · exact ((Real.continuous_mul_log.abs.measurable.ennreal_ofReal.indicator measurableSet_Ioc).comp
          measurable_fst).aemeasurable
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const _ (Real.continuous_mul_log.abs.measurable.ennreal_ofReal.indicator measurableSet_Ioc)]
      refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Ioc (0 : ℝ) M ∩ Ioi 0 = Ioc 0 M := inter_eq_left.mpr fun r hr => hr.1
      rw [hinter]
      have hcont : ContinuousOn (fun r : ℝ => |r * Real.log r|) (Icc 0 M) :=
        Real.continuous_mul_log.abs.continuousOn
      have hint_cc : IntegrableOn (fun r : ℝ => |r * Real.log r|) (Ioc 0 M) volume :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_cc (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
    refine ⟨(Real.measurable_log.comp measurable_norm).abs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)]
    exact h1

lemma integral_abs_log_norm_shift_le (R M : ℝ) (hM : 0 ≤ M) (y₀ : ℂ) (hy₀ : ‖y₀‖ ≤ M) :
    ∫ y in closedBall (0 : ℂ) R, |Real.log ‖y - y₀‖| ≤
      ∫ w in closedBall (0 : ℂ) (R + M), |Real.log ‖w‖| := by
  have hsub : (fun y : ℂ => y - y₀) '' closedBall (0 : ℂ) R ⊆ closedBall (0 : ℂ) (R + M) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    exact (norm_sub_le y y₀).trans (add_le_add hy hy₀)
  have hshift : ∫ y in closedBall (0 : ℂ) R, |Real.log ‖y - y₀‖| =
      ∫ w in (fun y : ℂ => y - y₀) '' closedBall (0 : ℂ) R, |Real.log ‖w‖| := by
    have hpre : (fun y : ℂ => y - y₀) '' closedBall (0 : ℂ) R =
        (fun w : ℂ => w + y₀) ⁻¹' closedBall (0 : ℂ) R := by
      ext w
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hw; exact ⟨w + y₀, hw, by simp⟩
    rw [hpre, ← integral_indicator measurableSet_closedBall,
      ← integral_indicator (measurableSet_closedBall.preimage (measurable_add_const y₀))]
    rw [← integral_sub_right_eq_self (fun w => ((fun w : ℂ => w + y₀) ⁻¹' closedBall (0 : ℂ) R).indicator
      (fun w => |Real.log ‖w‖|) w) y₀]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by simpa using hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by simpa using hy)]
  rw [hshift]
  exact setIntegral_mono_set (integrableOn_abs_log_norm_closedBall (R + M))
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hsub)

lemma uniform_lintegral_abs_log_evaluate (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : AffineForm n, normSqForm L = 1 →
      ∫⁻ z in (Set.pi univ (fun _ : Fin n => closedBall (0 : ℂ) R)) ×ˢ closedBall (0 : ℂ) R,
        ENNReal.ofReal |Real.log ‖evaluate L z‖| ≤ ENNReal.ofReal M := by
  set B_x : Set (Fin n → ℂ) := Set.pi univ (fun _ => closedBall (0 : ℂ) R)
  set B_y : Set ℂ := closedBall (0 : ℂ) R
  have hB_y_meas : MeasurableSet B_y := measurableSet_closedBall
  have hB_x_meas : MeasurableSet B_x := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hV_y : volume B_y < ⊤ := measure_closedBall_lt_top
  have hV_x : volume B_x < ⊤ := by
    rw [volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => hV_y
  set c₀ : ℝ := 1 / Real.sqrt (n + 2 : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  set c₁ : ℝ := c₀ / (2 * (n + 1 : ℝ) * (R + 1))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le_c₀ : c₁ ≤ c₀ := by
    dsimp [c₁]
    have hden : 1 ≤ 2 * (n + 1 : ℝ) * (R + 1) := by nlinarith
    exact div_le_self hc₀_pos.le hden
  set K₀ : ℝ := (1 + (n : ℝ) * R) / c₁
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  set J₁ : ℝ := |Real.log c₁| * (volume B_y).toReal +
      ∫ w in closedBall (0 : ℂ) (R + K₀), |Real.log ‖w‖|
  have hJ₁_nonneg : 0 ≤ J₁ := add_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
    (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)
  set J₂ : ℝ := max |Real.log (c₀ / 2)| |Real.log (1 + (n + 1 : ℝ) * R)|
  have hJ₂_nonneg : 0 ≤ J₂ := le_max_of_le_left (abs_nonneg _)
  set V_fin : ℝ := (volume B_y).toReal ^ n
  have hV_fin_nonneg : 0 ≤ V_fin := pow_nonneg ENNReal.toReal_nonneg n
  have hV_x_eq : (volume B_x).toReal = V_fin := by
    rw [volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, V_fin, B_y]
  refine ⟨max (V_fin * J₁) (V_fin * (volume B_y).toReal * J₂),
    le_max_of_le_left (mul_nonneg hV_fin_nonneg hJ₁_nonneg), ?_⟩
  intro L hL
  have hL1_le : ‖L.1‖ ≤ 1 := by
    have h1 : ‖L.1‖ ^ 2 ≤ 1 := by
      unfold normSqForm at hL
      have hsum : 0 ≤ ∑ i, ‖L.2.1 i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [sq_nonneg ‖L.2.2‖]
    nlinarith [norm_nonneg L.1]
  have hL21_le : ∀ i, ‖L.2.1 i‖ ≤ 1 := by
    intro i
    have h1 : ‖L.2.1 i‖ ^ 2 ≤ 1 := by
      unfold normSqForm at hL
      have hsum : ‖L.2.1 i‖ ^ 2 ≤ ∑ j, ‖L.2.1 j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖L.2.1 j‖) (Finset.mem_univ i)
      nlinarith [sq_nonneg ‖L.1‖, sq_nonneg ‖L.2.2‖]
    nlinarith [norm_nonneg (L.2.1 i)]
  have hL22_le : ‖L.2.2‖ ≤ 1 := by
    have h1 : ‖L.2.2‖ ^ 2 ≤ 1 := by
      unfold normSqForm at hL
      have hsum : 0 ≤ ∑ i, ‖L.2.1 i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [sq_nonneg ‖L.1‖]
    nlinarith [norm_nonneg L.2.2]
  have h_1d : ∀ (a : ℂ) (b : ℂ), c₁ ≤ ‖a‖ → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 + (n : ℝ) * R →
      ∫⁻ y in B_y, ENNReal.ofReal |Real.log ‖a * y + b‖| ≤ ENNReal.ofReal J₁ := by
    intro a b ha_ge ha_le hb_le
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hc₁_pos ha_ge
    have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
    have hlog_a : |Real.log ‖a‖| ≤ |Real.log c₁| := by
      rw [abs_of_nonpos (Real.log_nonpos ha_pos.le ha_le),
        abs_of_nonpos (Real.log_nonpos hc₁_pos.le (ha_ge.trans ha_le))]
      exact neg_le_neg (Real.log_le_log hc₁_pos ha_ge)
    have hy0_le : ‖-(b / a)‖ ≤ K₀ := by
      rw [norm_neg, norm_div]
      exact div_le_div₀ (by positivity) hb_le hc₁_pos ha_ge
    have hpt : ∀ y ∈ B_y,
        ENNReal.ofReal |Real.log ‖a * y + b‖| ≤
          ENNReal.ofReal |Real.log c₁| + ENNReal.ofReal |Real.log ‖y - (-(b / a))‖| := by
      intro y _
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : a * y + b = a * (y - (-(b / a))) := by field_simp; ring
      rw [heq, norm_mul]
      by_cases hy : y - -(b / a) = 0
      · simp [hy]
      · rw [Real.log_mul ha_pos.ne' (norm_ne_zero_iff.mpr hy)]
        exact (abs_add_le _ _).trans (add_le_add hlog_a le_rfl)
    calc ∫⁻ y in B_y, ENNReal.ofReal |Real.log ‖a * y + b‖|
        ≤ ∫⁻ y in B_y, (ENNReal.ofReal |Real.log c₁| + ENNReal.ofReal |Real.log ‖y - -(b / a)‖|) :=
          setLIntegral_mono' hB_y_meas hpt
      _ = ENNReal.ofReal |Real.log c₁| * volume B_y +
          ∫⁻ y in B_y, ENNReal.ofReal |Real.log ‖y - -(b / a)‖| := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal J₁ := by
          have hint_sh : IntegrableOn (fun y : ℂ => |Real.log ‖y - -(b / a)‖|) B_y volume := by
            have h1 := integrableOn_abs_log_norm_closedBall (R + K₀)
            have hsub : (fun y : ℂ => y - -(b / a)) '' B_y ⊆ closedBall (0 : ℂ) (R + K₀) := by
              rintro _ ⟨y, hy, rfl⟩
              rw [mem_closedBall_zero_iff] at hy ⊢
              exact (norm_sub_le y _).trans (add_le_add hy hy0_le)
            have hpre : (fun y : ℂ => y - -(b / a)) '' B_y =
                (fun w : ℂ => w + -(b / a)) ⁻¹' B_y := by
              ext w; simp only [mem_image, mem_preimage]
              exact ⟨fun ⟨y, hy, h⟩ => by subst h; simpa using hy, fun hw => ⟨w + -(b / a), hw, by simp⟩⟩
            have h2 := h1.mono_set hsub
            rw [hpre] at h2
            rw [← integrable_indicator_iff hB_y_meas]
            have h3 := (integrable_indicator_iff (hB_y_meas.preimage (measurable_add_const _))).mpr h2
            have h4 := h3.comp_sub_right (-(b / a))
            refine h4.congr (Eventually.of_forall fun y => ?_)
            dsimp only
            by_cases hy : y ∈ B_y
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by simpa using hy)]
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by simpa using hy)]
          rw [← ofReal_integral_eq_lintegral_ofReal hint_sh (Eventually.of_forall fun _ => abs_nonneg _),
            ← ENNReal.ofReal_toReal hV_y.ne, ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
              (setIntegral_nonneg hB_y_meas fun _ _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (integral_abs_log_norm_shift_le R K₀ hK₀_nonneg _ hy0_le))
  by_cases h22 : c₁ ≤ ‖L.2.2‖
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    swap
    · exact (((Real.measurable_log.comp (measurable_norm.comp
        ((measurable_const.add (Finset.measurable_sum _ fun i _ =>
          measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).add
          (measurable_const.mul measurable_snd)))).abs).ennreal_ofReal).aemeasurable
    calc ∫⁻ x in B_x, ∫⁻ y in B_y, ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖|
        ≤ ∫⁻ _x in B_x, ENNReal.ofReal J₁ := by
          refine setLIntegral_mono' hB_x_meas (fun x hx => ?_)
          have hb : ‖L.1 + ∑ i, L.2.1 i * x i‖ ≤ 1 + (n : ℝ) * R := by
            calc ‖L.1 + ∑ i, L.2.1 i * x i‖
                ≤ ‖L.1‖ + ∑ i, ‖L.2.1 i * x i‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
              _ ≤ 1 + ∑ _i : Fin n, (1 * R) := by
                  gcongr with i
                  rw [norm_mul]
                  exact mul_le_mul (hL21_le i) (mem_closedBall_zero_iff.mp (hx i (mem_univ i)))
                    (norm_nonneg _) zero_le_one
              _ = 1 + (n : ℝ) * R := by simp
          have heq : ∀ y : ℂ, evaluate L (x, y) = L.2.2 * y + (L.1 + ∑ i, L.2.1 i * x i) := by
            intro y; unfold evaluate; ring
          simp_rw [heq]
          exact h_1d L.2.2 (L.1 + ∑ i, L.2.1 i * x i) h22 hL22_le hb
      _ = ENNReal.ofReal J₁ * volume B_x := setLIntegral_const _ _
      _ = ENNReal.ofReal (V_fin * J₁) := by
          rw [← ENNReal.ofReal_toReal hV_x.ne, hV_x_eq, mul_comm, ENNReal.ofReal_mul hV_fin_nonneg]
      _ ≤ ENNReal.ofReal (max (V_fin * J₁) (V_fin * (volume B_y).toReal * J₂)) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · by_cases h21 : ∃ i : Fin n, c₁ ≤ ‖L.2.1 i‖
    · obtain ⟨i₀, hi₀⟩ := h21
      cases n with
      | zero => exact Fin.elim0 i₀
      | succ m =>
        have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i₀
        have hmeas_ev : Measurable (fun z : Chart (m + 1) => ENNReal.ofReal |Real.log ‖evaluate L z‖|) := by
          refine ((Real.measurable_log.comp (measurable_norm.comp ?_)).abs).ennreal_ofReal
          exact (measurable_const.add (Finset.measurable_sum _ fun i _ =>
            measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).add
            (measurable_const.mul measurable_snd)
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_symm _ hmeas_ev.aemeasurable]
        have hinner_y : ∀ y ∈ B_y,
            ∫⁻ x in B_x, ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖| ≤
              ENNReal.ofReal ((volume B_y).toReal ^ m * J₁) := by
          intro y hy
          let B_rest : Set (Fin m → ℂ) := Set.pi univ (fun _ => B_y)
          have hB_rest_meas : MeasurableSet B_rest := MeasurableSet.univ_pi fun _ => hB_y_meas
          have hpre : B_x = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i₀) ⁻¹' (B_y ×ˢ B_rest) := by
            ext x
            simp only [B_x, B_rest, mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies,
              MeasurableEquiv.piFinSuccAbove_apply]
            constructor
            · intro hx; exact ⟨hx i₀, fun j => hx (i₀.succAbove j)⟩
            · rintro ⟨h0, hr⟩ i
              by_cases hi : i = i₀
              · subst hi; exact h0
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                exact hr j
          rw [hpre, ← lintegral_indicator (hB_x_meas.congr (by rw [hpre]))]
          rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i₀).symm.measurableEmbedding]
          have hcongr : ∀ p : ℂ × (Fin m → ℂ),
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i₀) ⁻¹' (B_y ×ˢ B_rest)).indicator
                (fun x => ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖|)
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i₀).symm p) =
              (B_y ×ˢ B_rest).indicator
                (fun p => ENNReal.ofReal |Real.log ‖evaluate L (i₀.insertNth p.1 p.2, y)‖|) p := by
            intro p
            by_cases hp : p ∈ B_y ×ˢ B_rest
            · rw [Set.indicator_of_mem (by simpa using hp), Set.indicator_of_mem hp]
              rfl
            · rw [Set.indicator_of_notMem (by simpa using hp), Set.indicator_of_notMem hp]
          simp_rw [hcongr]
          rw [lintegral_indicator (hB_y_meas.prod hB_rest_meas),
            Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
          swap
          · exact (hmeas_ev.comp (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i₀).symm.measurable).prodMk
              measurable_const)).aemeasurable
          calc ∫⁻ x' in B_rest, ∫⁻ xi in B_y,
                  ENNReal.ofReal |Real.log ‖evaluate L (i₀.insertNth xi x', y)‖|
              ≤ ∫⁻ _x' in B_rest, ENNReal.ofReal J₁ := by
                refine setLIntegral_mono' hB_rest_meas (fun x' hx' => ?_)
                have heq : ∀ xi : ℂ,
                    evaluate L (i₀.insertNth xi x', y) =
                      L.2.1 i₀ * xi + (L.1 + (∑ j : Fin m, L.2.1 (i₀.succAbove j) * x' j) + L.2.2 * y) := by
                  intro xi
                  unfold evaluate
                  rw [Fin.sum_univ_succAbove _ i₀]
                  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                  ring
                simp_rw [heq]
                have hb : ‖L.1 + (∑ j : Fin m, L.2.1 (i₀.succAbove j) * x' j) + L.2.2 * y‖ ≤
                    1 + ((m + 1 : ℕ) : ℝ) * R := by
                  calc ‖L.1 + (∑ j : Fin m, L.2.1 (i₀.succAbove j) * x' j) + L.2.2 * y‖
                      ≤ ‖L.1‖ + (∑ j : Fin m, ‖L.2.1 (i₀.succAbove j) * x' j‖) + ‖L.2.2 * y‖ := by
                        linarith [norm_add_le (L.1 + ∑ j : Fin m, L.2.1 (i₀.succAbove j) * x' j) (L.2.2 * y),
                          norm_add_le L.1 (∑ j : Fin m, L.2.1 (i₀.succAbove j) * x' j),
                          norm_sum_le Finset.univ (fun j : Fin m => L.2.1 (i₀.succAbove j) * x' j)]
                    _ ≤ 1 + (∑ _j : Fin m, (1 * R)) + 1 * R := by
                        gcongr with j
                        · rw [norm_mul]
                          exact mul_le_mul (hL21_le _) (mem_closedBall_zero_iff.mp (hx' j (mem_univ j)))
                            (norm_nonneg _) zero_le_one
                        · rw [norm_mul]
                          exact mul_le_mul hL22_le (mem_closedBall_zero_iff.mp hy)
                            (norm_nonneg _) zero_le_one
                    _ = 1 + ((m + 1 : ℕ) : ℝ) * R := by simp; ring
                exact h_1d (L.2.1 i₀) _ hi₀ (hL21_le i₀) hb
            _ = ENNReal.ofReal J₁ * volume B_rest := setLIntegral_const _ _
            _ = ENNReal.ofReal ((volume B_y).toReal ^ m * J₁) := by
                have hV_rest : volume B_rest < ⊤ := by
                  rw [volume_pi, Measure.pi_pi]
                  exact ENNReal.prod_lt_top fun _ _ => hV_y
                have hV_rest_eq : (volume B_rest).toReal = (volume B_y).toReal ^ m := by
                  rw [volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
                  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                rw [← ENNReal.ofReal_toReal hV_rest.ne, hV_rest_eq, mul_comm,
                  ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg m)]
        calc ∫⁻ y in B_y, ∫⁻ x in B_x, ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖|
            ≤ ∫⁻ _y in B_y, ENNReal.ofReal ((volume B_y).toReal ^ m * J₁) :=
              setLIntegral_mono' hB_y_meas hinner_y
          _ = ENNReal.ofReal ((volume B_y).toReal ^ m * J₁) * volume B_y := setLIntegral_const _ _
          _ = ENNReal.ofReal (V_fin * J₁) := by
              have hvy : volume B_y = ENNReal.ofReal (volume B_y).toReal := (ENNReal.ofReal_toReal hV_y.ne).symm
              nth_rw 2 [hvy]
              rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg m) hJ₁_nonneg)]
              congr 1; dsimp [V_fin]; ring
          _ ≤ ENNReal.ofReal (max (V_fin * J₁) (V_fin * (volume B_y).toReal * J₂)) :=
              ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · push_neg at h22 h21
      have hL1_ge : c₀ ≤ ‖L.1‖ := by
        by_contra hlt
        push_neg at hlt
        have h1 : ‖L.1‖ ^ 2 < 1 / (n + 2 : ℝ) := by
          have : ‖L.1‖ ^ 2 < c₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg L.1]) hlt
          rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
        have h2 : ‖L.2.2‖ ^ 2 < 1 / (n + 2 : ℝ) := by
          have : ‖L.2.2‖ ^ 2 < c₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg L.2.2]) (h22.trans_le hc₁_le_c₀)
          rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
        have h3 : ∑ i : Fin n, ‖L.2.1 i‖ ^ 2 ≤ (n : ℝ) * (1 / (n + 2 : ℝ)) := by
          calc ∑ i : Fin n, ‖L.2.1 i‖ ^ 2
              ≤ ∑ _i : Fin n, (1 / (n + 2 : ℝ)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have : ‖L.2.1 i‖ ^ 2 ≤ c₀ ^ 2 :=
                  sq_le_sq' (by linarith [norm_nonneg (L.2.1 i)]) ((h21 i).le.trans hc₁_le_c₀)
                rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
            _ = (n : ℝ) * (1 / (n + 2 : ℝ)) := by simp
        unfold normSqForm at hL
        have hsum_lt : ‖L.1‖ ^ 2 + (∑ i, ‖L.2.1 i‖ ^ 2) + ‖L.2.2‖ ^ 2 <
            (n + 2 : ℝ) * (1 / (n + 2 : ℝ)) := by linarith
        rw [mul_one_div_cancel (by positivity : (n + 2 : ℝ) ≠ 0)] at hsum_lt
        linarith
      have hpt : ∀ z ∈ B_x ×ˢ B_y,
          ENNReal.ofReal |Real.log ‖evaluate L z‖| ≤ ENNReal.ofReal J₂ := by
        intro z hz
        refine ENNReal.ofReal_le_ofReal ?_
        have htail : ‖(∑ i, L.2.1 i * z.1 i) + L.2.2 * z.2‖ ≤ c₀ / 2 := by
          calc ‖(∑ i, L.2.1 i * z.1 i) + L.2.2 * z.2‖
              ≤ (∑ i, ‖L.2.1 i‖ * ‖z.1 i‖) + ‖L.2.2‖ * ‖z.2‖ := by
                have h1 := norm_add_le (∑ i, L.2.1 i * z.1 i) (L.2.2 * z.2)
                have h2 := norm_sum_le Finset.univ (fun i => L.2.1 i * z.1 i)
                simp_rw [norm_mul] at h1 h2 ⊢
                linarith
            _ ≤ (∑ _i : Fin n, (c₁ * R)) + c₁ * R := by
                gcongr with i
                · exact (h21 i).le
                · exact mem_closedBall_zero_iff.mp (hz.1 i (mem_univ i))
                · exact mem_closedBall_zero_iff.mp hz.2
            _ = (n + 1 : ℝ) * R * c₁ := by simp; ring
            _ ≤ c₀ / 2 := by
                dsimp [c₁]
                have hden : 0 < 2 * (n + 1 : ℝ) * (R + 1) := by positivity
                rw [mul_div_assoc', div_le_iff₀ hden]
                nlinarith
        have hlo : c₀ / 2 ≤ ‖evaluate L z‖ := by
          have h1 : evaluate L z = L.1 + ((∑ i, L.2.1 i * z.1 i) + L.2.2 * z.2) := by
            unfold evaluate; ring
          have h2 := norm_sub_norm_le L.1 (-((∑ i, L.2.1 i * z.1 i) + L.2.2 * z.2))
          rw [sub_neg_eq_add, norm_neg] at h2
          rw [h1]
          linarith
        have hhi : ‖evaluate L z‖ ≤ 1 + (n + 1 : ℝ) * R := by
          unfold evaluate
          calc ‖L.1 + (∑ i, L.2.1 i * z.1 i) + L.2.2 * z.2‖
              ≤ ‖L.1‖ + (∑ i, ‖L.2.1 i‖ * ‖z.1 i‖) + ‖L.2.2‖ * ‖z.2‖ := by
                have h1 := norm_add_le (L.1 + ∑ i, L.2.1 i * z.1 i) (L.2.2 * z.2)
                have h2 := norm_add_le L.1 (∑ i, L.2.1 i * z.1 i)
                have h3 := norm_sum_le Finset.univ (fun i => L.2.1 i * z.1 i)
                simp_rw [norm_mul] at h1 h3 ⊢
                linarith
            _ ≤ 1 + (∑ _i : Fin n, (1 * R)) + 1 * R := by
                gcongr with i
                · exact hL21_le i
                · exact mem_closedBall_zero_iff.mp (hz.1 i (mem_univ i))
                · exact mem_closedBall_zero_iff.mp hz.2
            _ = 1 + (n + 1 : ℝ) * R := by simp; ring
        rw [abs_le]
        constructor
        · have hlog1 : Real.log (c₀ / 2) ≤ Real.log ‖evaluate L z‖ :=
            Real.log_le_log (by positivity) hlo
          have h2 : -J₂ ≤ Real.log (c₀ / 2) := by
            have := neg_abs_le (Real.log (c₀ / 2))
            linarith [le_max_left |Real.log (c₀ / 2)| |Real.log (1 + (n + 1 : ℝ) * R)|]
          linarith
        · have hlog2 : Real.log ‖evaluate L z‖ ≤ Real.log (1 + (n + 1 : ℝ) * R) :=
            Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
          have h2 : Real.log (1 + (n + 1 : ℝ) * R) ≤ J₂ :=
            (le_abs_self _).trans (le_max_right _ _)
          linarith
      calc ∫⁻ z in B_x ×ˢ B_y, ENNReal.ofReal |Real.log ‖evaluate L z‖|
          ≤ ∫⁻ _z in B_x ×ˢ B_y, ENNReal.ofReal J₂ := setLIntegral_mono' (hB_x_meas.prod hB_y_meas) hpt
        _ = ENNReal.ofReal J₂ * volume (B_x ×ˢ B_y) := setLIntegral_const _ _
        _ = ENNReal.ofReal (V_fin * (volume B_y).toReal * J₂) := by
            have hvy : volume B_y = ENNReal.ofReal (volume B_y).toReal := (ENNReal.ofReal_toReal hV_y.ne).symm
            rw [Measure.volume_eq_prod, Measure.prod_prod, ← ENNReal.ofReal_toReal hV_x.ne, hV_x_eq]
            nth_rw 1 [hvy]
            rw [← ENNReal.ofReal_mul hV_fin_nonneg, ← ENNReal.ofReal_mul hJ₂_nonneg]
            congr 1; ring
        _ ≤ ENNReal.ofReal (max (V_fin * J₁) (V_fin * (volume B_y).toReal * J₂)) :=
            ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ### 2D Laplacian of log ‖y‖ -/

noncomputable def lap2D (ψ : ℂ → ℝ) (y : ℂ) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => ψ (y + (t : ℂ))) 0 +
  iteratedDeriv 2 (fun t : ℝ => ψ (y + (t : ℂ) * Complex.I)) 0

lemma hasDerivAt_line (ψ : ℂ → ℝ) (hψ : Differentiable ℝ ψ) (y v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (y + (s : ℂ) * v)) (fderiv ℝ ψ (y + (t : ℂ) * v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ => y + (s : ℂ) * v) v t := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add y
    simpa using this
  exact (hψ (y + (t : ℂ) * v)).hasFDerivAt.comp_hasDerivAt t h1

lemma contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (v : E) :
    ContDiff ℝ ⊤ (fun w => fderiv ℝ f w v) :=
  (hf.fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma iteratedDeriv_two_line (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) (y v : ℂ) :
    iteratedDeriv 2 (fun t : ℝ => ψ (y + (t : ℂ) * v)) 0 =
      fderiv ℝ (fun w => fderiv ℝ ψ w v) y v := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun t : ℝ => ψ (y + (t : ℂ) * v)) =
      fun t : ℝ => fderiv ℝ ψ (y + (t : ℂ) * v) v := by
    ext t
    exact (hasDerivAt_line ψ (hψ.differentiable (by simp)) y v t).deriv
  rw [h1]
  have hf : Differentiable ℝ (fun w => fderiv ℝ ψ w v) :=
    (contDiff_fderiv_apply hψ v).differentiable (by simp)
  simpa using (hasDerivAt_line (fun w => fderiv ℝ ψ w v) hf y v 0).deriv

lemma lap2D_eq_fderiv (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) (y : ℂ) :
    lap2D ψ y =
      fderiv ℝ (fun w => fderiv ℝ ψ w 1) y 1 +
      fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) y Complex.I := by
  unfold lap2D
  have h1 := iteratedDeriv_two_line ψ hψ y 1
  simp only [mul_one] at h1
  rw [h1, iteratedDeriv_two_line ψ hψ y Complex.I]

lemma continuous_lap2D (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) : Continuous (lap2D ψ) := by
  have heq : lap2D ψ = fun y =>
      fderiv ℝ (fun w => fderiv ℝ ψ w 1) y 1 +
      fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) y Complex.I := by
    ext y; exact lap2D_eq_fderiv ψ hψ y
  rw [heq]
  exact (contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) 1).continuous.add
    (contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) Complex.I).continuous

lemma lap2D_support_subset (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) :
    tsupport (lap2D ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ isClosed_closure
  intro y hy
  by_contra hnot
  have hopen : IsOpen (tsupport ψ)ᶜ := isClosed_closure.isOpen_compl
  have hev : ψ =ᶠ[𝓝 y] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with w hw
    by_contra hne
    exact hw (subset_tsupport ψ (Function.mem_support.mpr hne))
  have h1 : (fun t : ℝ => ψ (y + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hc : ContinuousAt (fun t : ℝ => y + (t : ℂ)) 0 := by fun_prop
    have h0 : y + ((0 : ℝ) : ℂ) = y := by simp
    have ht : Tendsto (fun t : ℝ => y + (t : ℂ)) (𝓝 0) (𝓝 y) := by
      simpa [h0] using hc.tendsto
    exact ht.eventually hev
  have h2 : (fun t : ℝ => ψ (y + (t : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hc : ContinuousAt (fun t : ℝ => y + (t : ℂ) * Complex.I) 0 := by fun_prop
    have h0 : y + ((0 : ℝ) : ℂ) * Complex.I = y := by simp
    have ht : Tendsto (fun t : ℝ => y + (t : ℂ) * Complex.I) (𝓝 0) (𝓝 y) := by
      simpa [h0] using hc.tendsto
    exact ht.eventually hev
  have hval : lap2D ψ y = 0 := by
    unfold lap2D
    rw [h1.iteratedDeriv_eq 2, h2.iteratedDeriv_eq 2]
    simp
  exact hy hval

lemma integral_lap2D_eq_zero (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) (hsupp : HasCompactSupport ψ) :
    ∫ y : ℂ, lap2D ψ y = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hR_pos : ∃ M : ℝ, 0 < M ∧ ∀ y : ℂ, M ≤ ‖y‖ → ψ y = 0 ∧ fderiv ℝ ψ y = 0 := by
    refine ⟨max R 0 + 1, by positivity, fun y hy => ?_⟩
    have hnot : y ∉ tsupport ψ := by
      intro hm
      have h1 := mem_closedBall_zero_iff.mp (hR hm)
      linarith [le_max_left R 0]
    have hopen : IsOpen (tsupport ψ)ᶜ := isClosed_closure.isOpen_compl
    have hev : ψ =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with w hw
      by_contra hne
      exact hw (subset_tsupport ψ (Function.mem_support.mpr hne))
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp⟩
  obtain ⟨M, hM_pos, hvanish⟩ := hR_pos
  have h1_int : Integrable (fun y : ℂ => fderiv ℝ (fun w => fderiv ℝ ψ w 1) y 1) volume := by
    have hc : Continuous (fun y : ℂ => fderiv ℝ (fun w => fderiv ℝ ψ w 1) y 1) :=
      (contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) 1).continuous
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact (fun y hy => ?_)
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne; exact hw (subset_tsupport ψ (Function.mem_support.mpr hne))
    have hev1 : (fun w => fderiv ℝ ψ w 1) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with w hw
      rw [hw.fderiv_eq, show (0 : ℂ → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]; rfl
    have hval : fderiv ℝ (fun w => fderiv ℝ ψ w 1) y 1 = 0 := by
      rw [hev1.fderiv_eq, show (0 : ℂ → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]; rfl
    exact hy hval
  have h2_int : Integrable (fun y : ℂ => fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) y Complex.I) volume := by
    have hc : Continuous (fun y : ℂ => fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) y Complex.I) :=
      (contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) Complex.I).continuous
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact (fun y hy => ?_)
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne; exact hw (subset_tsupport ψ (Function.mem_support.mpr hne))
    have hev1 : (fun w => fderiv ℝ ψ w Complex.I) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with w hw
      rw [hw.fderiv_eq, show (0 : ℂ → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]; rfl
    have hval : fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) y Complex.I = 0 := by
      rw [hev1.fderiv_eq, show (0 : ℂ → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]; rfl
    exact hy hval
  simp_rw [lap2D_eq_fderiv ψ hψ]
  rw [integral_add h1_int h2_int]
  have hI1 : ∫ y : ℂ, fderiv ℝ (fun w => fderiv ℝ ψ w 1) y 1 = 0 := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hint' : Integrable (fun p : ℝ × ℝ =>
        fderiv ℝ (fun w => fderiv ℝ ψ w 1) (Complex.measurableEquivRealProd.symm p) 1) volume :=
      (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr h1_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
    have hsupp_a : ∀ a : ℝ, M < |a| →
        fderiv ℝ (fun w => fderiv ℝ ψ w 1) (Complex.measurableEquivRealProd.symm (a, b)) 1 = 0 := by
      intro a ha
      have hnorm : M < ‖Complex.measurableEquivRealProd.symm (a, b)‖ := by
        calc M < |a| := ha
          _ = |(Complex.measurableEquivRealProd.symm (a, b)).re| := by simp
          _ ≤ ‖Complex.measurableEquivRealProd.symm (a, b)‖ := Complex.abs_re_le_norm _
      have hev : (fun w => fderiv ℝ ψ w 1) =ᶠ[𝓝 (Complex.measurableEquivRealProd.symm (a, b))] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with w hw
        rw [(hvanish w hw.le).2]; rfl
      rw [hev.fderiv_eq, show (0 : ℂ → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]; rfl
    have hbox2 : ∫ a : ℝ, fderiv ℝ (fun w => fderiv ℝ ψ w 1) (Complex.measurableEquivRealProd.symm (a, b)) 1 =
        ∫ a in (-(M + 1))..(M + 1), fderiv ℝ (fun w => fderiv ℝ ψ w 1) (Complex.measurableEquivRealProd.symm (a, b)) 1 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_).symm
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
      refine hsupp_a a ?_
      rcases ha with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    dsimp only
    rw [hbox2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a : ℝ => fderiv ℝ ψ (Complex.measurableEquivRealProd.symm (a, b)) 1)
      (f' := fun a : ℝ => fderiv ℝ (fun w => fderiv ℝ ψ w 1) (Complex.measurableEquivRealProd.symm (a, b)) 1)
      (fun a _ => by
        have heq : (fun s : ℝ => fderiv ℝ ψ (Complex.measurableEquivRealProd.symm (s, b)) 1) =
            fun s : ℝ => fderiv ℝ ψ (Complex.measurableEquivRealProd.symm (0, b) + (s : ℂ) * 1) 1 := by
          ext s; congr 2; apply Complex.ext <;> simp
        have heq' : Complex.measurableEquivRealProd.symm (a, b) =
            Complex.measurableEquivRealProd.symm (0, b) + (a : ℂ) * 1 := by
          apply Complex.ext <;> simp
        rw [heq, heq']
        exact hasDerivAt_line (fun w => fderiv ℝ ψ w 1)
          ((contDiff_fderiv_apply hψ 1).differentiable (by simp))
          (Complex.measurableEquivRealProd.symm (0, b)) 1 a)
      (((contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) 1).continuous.comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable (-(M + 1)) (M + 1))
    rw [hftc]
    have hv1 := (hvanish (Complex.measurableEquivRealProd.symm (M + 1, b)) (by
      calc M ≤ M + 1 := by linarith
        _ ≤ |M + 1| := le_abs_self _
        _ = |(Complex.measurableEquivRealProd.symm (M + 1, b)).re| := by simp
        _ ≤ ‖Complex.measurableEquivRealProd.symm (M + 1, b)‖ :=
            Complex.abs_re_le_norm (Complex.measurableEquivRealProd.symm (M + 1, b)))).2
    have hv2 := (hvanish (Complex.measurableEquivRealProd.symm (-(M + 1), b)) (by
      calc M ≤ M + 1 := by linarith
        _ = |-(M + 1)| := by rw [abs_neg, abs_of_pos (by linarith)]
        _ = |(Complex.measurableEquivRealProd.symm (-(M + 1), b)).re| := by simp
        _ ≤ ‖Complex.measurableEquivRealProd.symm (-(M + 1), b)‖ :=
            Complex.abs_re_le_norm (Complex.measurableEquivRealProd.symm (-(M + 1), b)))).2
    rw [hv1, hv2]; simp
  have hI2 : ∫ y : ℂ, fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) y Complex.I = 0 := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hint' : Integrable (fun p : ℝ × ℝ =>
        fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) (Complex.measurableEquivRealProd.symm p) Complex.I) volume :=
      (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr h2_int
    rw [Measure.volume_eq_prod, integral_prod _ hint']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
    have hsupp_b : ∀ b : ℝ, M < |b| →
        fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) (Complex.measurableEquivRealProd.symm (a, b)) Complex.I = 0 := by
      intro b hb
      have hnorm : M < ‖Complex.measurableEquivRealProd.symm (a, b)‖ := by
        calc M < |b| := hb
          _ = |(Complex.measurableEquivRealProd.symm (a, b)).im| := by simp
          _ ≤ ‖Complex.measurableEquivRealProd.symm (a, b)‖ := Complex.abs_im_le_norm _
      have hev : (fun w => fderiv ℝ ψ w Complex.I) =ᶠ[𝓝 (Complex.measurableEquivRealProd.symm (a, b))] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with w hw
        rw [(hvanish w hw.le).2]; rfl
      rw [hev.fderiv_eq, show (0 : ℂ → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]; rfl
    have hbox2 : ∫ b : ℝ, fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) (Complex.measurableEquivRealProd.symm (a, b)) Complex.I =
        ∫ b in (-(M + 1))..(M + 1),
          fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) (Complex.measurableEquivRealProd.symm (a, b)) Complex.I := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb => ?_).symm
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hb
      refine hsupp_b b ?_
      rcases hb with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    dsimp only
    rw [hbox2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b : ℝ => fderiv ℝ ψ (Complex.measurableEquivRealProd.symm (a, b)) Complex.I)
      (f' := fun b : ℝ => fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) (Complex.measurableEquivRealProd.symm (a, b)) Complex.I)
      (fun b _ => by
        have heq : (fun s : ℝ => fderiv ℝ ψ (Complex.measurableEquivRealProd.symm (a, s)) Complex.I) =
            fun s : ℝ => fderiv ℝ ψ (Complex.measurableEquivRealProd.symm (a, 0) + (s : ℂ) * Complex.I) Complex.I := by
          ext s; congr 2; apply Complex.ext <;> simp
        have heq' : Complex.measurableEquivRealProd.symm (a, b) =
            Complex.measurableEquivRealProd.symm (a, 0) + (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [heq, heq']
        exact hasDerivAt_line (fun w => fderiv ℝ ψ w Complex.I)
          ((contDiff_fderiv_apply hψ Complex.I).differentiable (by simp))
          (Complex.measurableEquivRealProd.symm (a, 0)) Complex.I b)
      (((contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) Complex.I).continuous.comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-(M + 1)) (M + 1))
    rw [hftc]
    have hv1 := (hvanish (Complex.measurableEquivRealProd.symm (a, M + 1)) (by
      calc M ≤ M + 1 := by linarith
        _ ≤ |M + 1| := le_abs_self _
        _ = |(Complex.measurableEquivRealProd.symm (a, M + 1)).im| := by simp
        _ ≤ ‖Complex.measurableEquivRealProd.symm (a, M + 1)‖ :=
            Complex.abs_im_le_norm (Complex.measurableEquivRealProd.symm (a, M + 1)))).2
    have hv2 := (hvanish (Complex.measurableEquivRealProd.symm (a, -(M + 1))) (by
      calc M ≤ M + 1 := by linarith
        _ = |-(M + 1)| := by rw [abs_neg, abs_of_pos (by linarith)]
        _ = |(Complex.measurableEquivRealProd.symm (a, -(M + 1))).im| := by simp
        _ ≤ ‖Complex.measurableEquivRealProd.symm (a, -(M + 1))‖ :=
            Complex.abs_im_le_norm (Complex.measurableEquivRealProd.symm (a, -(M + 1))))).2
    rw [hv1, hv2]; simp
  rw [hI1, hI2, add_zero]

set_option maxHeartbeats 800000 in
lemma integral_log_mul_lap2D (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) (hsupp : HasCompactSupport ψ) :
    ∫ y : ℂ, Real.log ‖y‖ * lap2D ψ y = 2 * Real.pi * ψ 0 := by
  have hlap_cont : Continuous (lap2D ψ) := continuous_lap2D ψ hψ
  have hlap_supp : HasCompactSupport (lap2D ψ) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
      ((subset_tsupport _).trans (lap2D_support_subset ψ hψ))
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hvanish : ∀ y : ℂ, R ≤ ‖y‖ → ψ y = 0 ∧ fderiv ℝ ψ y = 0 ∧ lap2D ψ y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport ψ := by
      intro hm
      have h1 := mem_closedBall_zero_iff.mp (hR₀ hm)
      linarith [le_max_left R₀ 0]
    have hev : ψ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne; exact hw (subset_tsupport ψ (Function.mem_support.mpr hne))
    refine ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp, ?_⟩
    by_contra hne
    exact hnot (lap2D_support_subset ψ hψ (subset_tsupport _ (Function.mem_support.mpr hne)))
  let P : ℝ → ℝ → ℂ := fun r θ => (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)
  let ur : ℝ → ℂ := fun θ => Real.cos θ + Real.sin θ * Complex.I
  let uth : ℝ → ℂ := fun θ => -Real.sin θ + Real.cos θ * Complex.I
  let D1 : ℂ → ℝ := fun w => fderiv ℝ ψ w 1
  let D2 : ℂ → ℝ := fun w => fderiv ℝ ψ w Complex.I
  let D11 : ℂ → ℝ := fun w => fderiv ℝ D1 w 1
  let D12 : ℂ → ℝ := fun w => fderiv ℝ D1 w Complex.I
  let D21 : ℂ → ℝ := fun w => fderiv ℝ D2 w 1
  let D22 : ℂ → ℝ := fun w => fderiv ℝ D2 w Complex.I
  have hD1_diff : Differentiable ℝ D1 := (contDiff_fderiv_apply hψ 1).differentiable (by simp)
  have hD2_diff : Differentiable ℝ D2 := (contDiff_fderiv_apply hψ Complex.I).differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hfderiv_decomp : ∀ (f : ℂ → ℝ) (w : ℂ) (a b : ℝ),
      fderiv ℝ f w ((a : ℂ) + (b : ℂ) * Complex.I) =
        a * fderiv ℝ f w 1 + b * fderiv ℝ f w Complex.I := by
    intro f w a b
    have h1 : (a : ℂ) + (b : ℂ) * Complex.I = a • (1 : ℂ) + b • Complex.I := by
      simp [Complex.real_smul]
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let gr : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * D1 (P r θ) + Real.sin θ * D2 (P r θ)
  let grr : ℝ → ℝ → ℝ := fun r θ =>
    Real.cos θ * (Real.cos θ * D11 (P r θ) + Real.sin θ * D12 (P r θ)) +
    Real.sin θ * (Real.cos θ * D21 (P r θ) + Real.sin θ * D22 (P r θ))
  let gth : ℝ → ℝ → ℝ := fun r θ =>
    r * (-Real.sin θ * D1 (P r θ) + Real.cos θ * D2 (P r θ))
  let gthth : ℝ → ℝ → ℝ := fun r θ =>
    r * (-Real.cos θ * D1 (P r θ) - Real.sin θ * D2 (P r θ) +
      (-Real.sin θ) * (r * (-Real.sin θ * D11 (P r θ) + Real.cos θ * D12 (P r θ))) +
      Real.cos θ * (r * (-Real.sin θ * D21 (P r θ) + Real.cos θ * D22 (P r θ))))
  have hP_r : ∀ r θ, HasDerivAt (fun s => P s θ) (ur θ) r := by
    intro r θ
    have := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (ur θ)
    simpa [P, ur] using this
  have hP_th : ∀ r θ, HasDerivAt (fun t => P r t) ((r : ℂ) * uth θ) θ := by
    intro r θ
    have h1 : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) * Complex.I) ((Real.cos θ : ℂ) * Complex.I) θ :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).mul_const Complex.I).congr_deriv (by simp)
    exact (h1.add h2).const_mul (r : ℂ)
  have h_gr : ∀ r θ, HasDerivAt (fun s => ψ (P s θ)) (gr r θ) r := by
    intro r θ
    have h := (hψ_diff (P r θ)).hasFDerivAt.comp_hasDerivAt r (hP_r r θ)
    change HasDerivAt (fun s => ψ (P s θ)) (fderiv ℝ ψ (P r θ) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) r at h
    rw [hfderiv_decomp] at h
    exact h
  have h_grr : ∀ r θ, HasDerivAt (fun s => gr s θ) (grr r θ) r := by
    intro r θ
    have h1 := ((hD1_diff (P r θ)).hasFDerivAt.comp_hasDerivAt r (hP_r r θ)).const_mul (Real.cos θ)
    have h2 := ((hD2_diff (P r θ)).hasFDerivAt.comp_hasDerivAt r (hP_r r θ)).const_mul (Real.sin θ)
    change HasDerivAt (fun s => Real.cos θ * D1 (P s θ))
      (Real.cos θ * fderiv ℝ D1 (P r θ) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) r at h1
    change HasDerivAt (fun s => Real.sin θ * D2 (P s θ))
      (Real.sin θ * fderiv ℝ D2 (P r θ) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) r at h2
    rw [hfderiv_decomp] at h1 h2
    exact h1.add h2
  have h_gth : ∀ r θ, HasDerivAt (fun t => gth r t) (gthth r θ) θ := by
    intro r θ
    have huth_eq : (r : ℂ) * uth θ = ((-r * Real.sin θ : ℝ) : ℂ) + ((r * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      simp [uth]; ring
    have hD1_th : HasDerivAt (fun t => D1 (P r t))
        (r * (-Real.sin θ * D11 (P r θ) + Real.cos θ * D12 (P r θ))) θ := by
      have h := (hD1_diff (P r θ)).hasFDerivAt.comp_hasDerivAt θ (hP_th r θ)
      rw [huth_eq, hfderiv_decomp] at h
      exact h.congr_deriv (by dsimp [D11, D12]; ring)
    have hD2_th : HasDerivAt (fun t => D2 (P r t))
        (r * (-Real.sin θ * D21 (P r θ) + Real.cos θ * D22 (P r θ))) θ := by
      have h := (hD2_diff (P r θ)).hasFDerivAt.comp_hasDerivAt θ (hP_th r θ)
      rw [huth_eq, hfderiv_decomp] at h
      exact h.congr_deriv (by dsimp [D21, D22]; ring)
    have hterm1 : HasDerivAt (fun t => -Real.sin t * D1 (P r t))
        (-Real.cos θ * D1 (P r θ) + -Real.sin θ * (r * (-Real.sin θ * D11 (P r θ) + Real.cos θ * D12 (P r θ)))) θ :=
      (Real.hasDerivAt_sin θ).neg.mul hD1_th
    have hterm2 : HasDerivAt (fun t => Real.cos t * D2 (P r t))
        (-Real.sin θ * D2 (P r θ) + Real.cos θ * (r * (-Real.sin θ * D21 (P r θ) + Real.cos θ * D22 (P r θ)))) θ :=
      (Real.hasDerivAt_cos θ).mul hD2_th
    have hall := (hterm1.add hterm2).const_mul r
    exact hall.congr_deriv (by dsimp [gthth]; ring)
  have hpolar_lap : ∀ r θ, 0 < r →
      r * lap2D ψ (P r θ) = (gr r θ + r * grr r θ) + r⁻¹ * gthth r θ := by
    intro r θ hr
    rw [lap2D_eq_fderiv ψ hψ]
    dsimp [gr, grr, gthth, D1, D2, D11, D12, D21, D22]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    linear_combination r * (fderiv ℝ (fun w => fderiv ℝ ψ w 1) (P r θ) 1 +
      fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) (P r θ) Complex.I) * (1 - hcs)
  have hH_deriv : ∀ r θ, 0 < r →
      HasDerivAt (fun s => Real.log s * (s * gr s θ) - ψ (P s θ))
        (Real.log r * (gr r θ + r * grr r θ)) r := by
    intro r θ hr
    have h1 : HasDerivAt (fun s => s * gr s θ) (1 * gr r θ + r * grr r θ) r :=
      (hasDerivAt_id r).mul (h_grr r θ)
    have h2 : HasDerivAt (fun s => Real.log s * (s * gr s θ))
        (r⁻¹ * (r * gr r θ) + Real.log r * (1 * gr r θ + r * grr r θ)) r :=
      (Real.hasDerivAt_log hr.ne').mul h1
    have h3 := h2.sub (h_gr r θ)
    exact h3.congr_deriv (by rw [inv_mul_cancel_left₀ hr.ne']; ring)
  have hgthth_zero : ∀ r : ℝ, ∫ θ in (-Real.pi)..Real.pi, gthth r θ = 0 := by
    intro r
    have hcont : Continuous (fun θ => gthth r θ) := by
      have hP_cont : Continuous (fun θ => P r θ) := by dsimp [P]; fun_prop
      have hD1c : Continuous D1 := hD1_diff.continuous
      have hD2c : Continuous D2 := hD2_diff.continuous
      have hD11c : Continuous D11 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) 1).continuous
      have hD12c : Continuous D12 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) Complex.I).continuous
      have hD21c : Continuous D21 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) 1).continuous
      have hD22c : Continuous D22 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) Complex.I).continuous
      dsimp [gthth]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h_gth r θ) (hcont.intervalIntegrable _ _)]
    dsimp [gth, P]
    simp [Real.sin_neg, Real.cos_neg]
  have hε_eq : ∀ ε : ℝ, 0 < ε → ε < R →
      ∫ p in Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)) =
      ∫ θ in (-Real.pi)..Real.pi, (ψ (P ε θ) - Real.log ε * (ε * gr ε θ)) := by
    intro ε hε hεR
    have hcongr1 : ∀ p ∈ Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)) =
          Real.log p.1 * (gr p.1 p.2 + p.1 * grr p.1 p.2) +
          (Real.log p.1 * p.1⁻¹) * gthth p.1 p.2 := by
      intro p hp
      have hr : 0 < p.1 := lt_trans hε hp.1.1
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
      have hpP : Complex.polarCoord.symm p = P p.1 p.2 := by simp [P]
      rw [hpP]
      have hlap := hpolar_lap p.1 p.2 hr
      calc p.1 * (Real.log p.1 * lap2D ψ (P p.1 p.2))
          = Real.log p.1 * (p.1 * lap2D ψ (P p.1 p.2)) := by ring
        _ = Real.log p.1 * ((gr p.1 p.2 + p.1 * grr p.1 p.2) + p.1⁻¹ * gthth p.1 p.2) := by rw [hlap]
        _ = Real.log p.1 * (gr p.1 p.2 + p.1 * grr p.1 p.2) +
            (Real.log p.1 * p.1⁻¹) * gthth p.1 p.2 := by ring
    rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) hcongr1]
    have hP_cont2 : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := by dsimp [P]; fun_prop
    have hD1c : Continuous D1 := hD1_diff.continuous
    have hD2c : Continuous D2 := hD2_diff.continuous
    have hD11c : Continuous D11 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) 1).continuous
    have hD12c : Continuous D12 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ 1) Complex.I).continuous
    have hD21c : Continuous D21 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) 1).continuous
    have hD22c : Continuous D22 := (contDiff_fderiv_apply (contDiff_fderiv_apply hψ Complex.I) Complex.I).continuous
    have hlog_cont : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1) (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) :=
      ContinuousOn.comp Real.continuousOn_log continuous_fst.continuousOn (fun p hp => (lt_of_lt_of_le hε hp.1.1).ne')
    have hinv_cont : ContinuousOn (fun p : ℝ × ℝ => p.1⁻¹) (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) :=
      ContinuousOn.inv₀ continuous_fst.continuousOn (fun p hp => (lt_of_lt_of_le hε hp.1.1).ne')
    have hgr_cont : Continuous (fun p : ℝ × ℝ => gr p.1 p.2) := by dsimp [gr]; fun_prop
    have hgrr_cont : Continuous (fun p : ℝ × ℝ => grr p.1 p.2) := by dsimp [grr]; fun_prop
    have hgthth_cont : Continuous (fun p : ℝ × ℝ => gthth p.1 p.2) := by dsimp [gthth]; fun_prop
    have hint1 : IntegrableOn (fun p : ℝ × ℝ => Real.log p.1 * (gr p.1 p.2 + p.1 * grr p.1 p.2))
        (Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      refine ((hlog_cont.mul (hgr_cont.add (continuous_fst.mul hgrr_cont)).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    have hint2 : IntegrableOn (fun p : ℝ × ℝ => (Real.log p.1 * p.1⁻¹) * gthth p.1 p.2)
        (Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      refine (((hlog_cont.mul hinv_cont).mul hgthth_cont.continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    rw [integral_add hint1 hint2]
    have hpart2 : ∫ p in Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi, (Real.log p.1 * p.1⁻¹) * gthth p.1 p.2 = 0 := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod _ (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint2; exact hint2)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        hgthth_zero r, mul_zero]
      rfl
    rw [hpart2, add_zero, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint1; exact hint1)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    rw [← intervalIntegral.integral_of_le hεR.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.log s * (s * gr s θ) - ψ (P s θ))
      (f' := fun s => Real.log s * (gr s θ + s * grr s θ))
      (fun s hs => by
        rw [uIcc_of_le hεR.le] at hs
        exact hH_deriv s θ (lt_of_lt_of_le hε hs.1))
      ((ContinuousOn.mul (Real.continuousOn_log.mono fun s hs => by rw [uIcc_of_le hεR.le] at hs; exact (lt_of_lt_of_le hε hs.1).ne')
        ((hgr_cont.comp (continuous_id.prodMk continuous_const)).add
          (continuous_id.mul (hgrr_cont.comp (continuous_id.prodMk continuous_const)))).continuousOn).intervalIntegrable)
    rw [hftc]
    have hPR : ‖P R θ‖ = R := by
      have : P R θ = Complex.polarCoord.symm (R, θ) := by simp [P]
      rw [this, Complex.norm_polarCoord_symm, abs_of_pos hR_pos]
    have hvanR := hvanish (P R θ) hPR.ge
    have hgrR : gr R θ = 0 := by
      dsimp [gr, D1, D2]
      rw [hvanR.2.1]; simp
    rw [hvanR.1, hgrR]
    ring
  have hLHS_int : Integrable (fun y : ℂ => Real.log ‖y‖ * lap2D ψ y) volume := by
    obtain ⟨C, hC⟩ := hlap_supp.exists_bound_of_continuous hlap_cont
    have hdom : Integrable (fun y : ℂ => (closedBall (0 : ℂ) R).indicator (fun w => C * |Real.log ‖w‖|) y) volume :=
      IntegrableOn.integrable_indicator ((integrableOn_abs_log_norm_closedBall R).const_mul C) measurableSet_closedBall
    refine hdom.mono' ((Real.measurable_log.comp measurable_norm).mul hlap_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hy, norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC y) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      have hge : R ≤ ‖y‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hy)
      rw [(hvanish y hge).2.2, mul_zero, norm_zero]
  have hLHS_polar :
      ∫ y : ℂ, Real.log ‖y‖ * lap2D ψ y =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)) := by
    rw [← Complex.integral_comp_polarCoord_symm]
    simp [polarCoord_target, smul_eq_mul]
  have hpolar_int : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn
      (fun x : ℝ × ℝ => Real.log ‖Complex.measurableEquivRealProd.symm x‖ *
        lap2D ψ (Complex.measurableEquivRealProd.symm x))).mp
    have h2 : Integrable (fun x : ℝ × ℝ => Real.log ‖Complex.measurableEquivRealProd.symm x‖ *
        lap2D ψ (Complex.measurableEquivRealProd.symm x)) volume :=
      (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hLHS_int
    have h3 := h1 h2.integrableOn
    refine h3.congr_fun (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1, smul_eq_mul]
    rfl
  have hLHS_tend : Tendsto (fun ε : ℝ =>
      ∫ p in Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : ℂ, Real.log ‖y‖ * lap2D ψ y)) := by
    rw [hLHS_polar]
    have hcongr_ind : ∀ ε : ℝ, 0 < ε →
        ∫ p in Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          (Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p => p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p))) p := by
      intro ε hε
      rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
      have : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi) =
          Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi :=
        inter_eq_right.mpr fun p hp => ⟨lt_trans hε hp.1.1, hp.2⟩
      rw [this]
    have hlim_ind : Tendsto (fun ε : ℝ =>
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          (Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p => p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p))) p)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p => ‖p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p))‖)
        ?_ ?_ hpolar_int.norm ?_
      · exact Eventually.of_forall fun ε =>
          hpolar_int.aestronglyMeasurable.indicator (measurableSet_Ioc.prod measurableSet_Ioo)
      · exact Eventually.of_forall fun ε => Eventually.of_forall fun p => norm_indicator_le_norm_self _ _
      · refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
        by_cases hRle : p.1 ≤ R
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hp.1] with ε hε
          have hmem : p ∈ Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hε.2, hRle⟩, hp.2⟩
          rw [Set.indicator_of_mem hmem]
        · push_neg at hRle
          have hzero : lap2D ψ (Complex.polarCoord.symm p) = 0 :=
            (hvanish _ (by rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]; exact hRle.le)).2.2
          have hnotmem : ∀ ε : ℝ, p ∉ Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi :=
            fun ε hm => not_le.mpr hRle hm.1.2
          simp_rw [Set.indicator_of_notMem (hnotmem _), hzero, mul_zero]
          exact tendsto_const_nhds
    refine hlim_ind.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hcongr_ind ε hε).symm
  have hRHS_tend : Tendsto (fun ε : ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, (ψ (P ε θ) - Real.log ε * (ε * gr ε θ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * ψ 0)) := by
    have hconst : ∫ _θ in (-Real.pi)..Real.pi, ψ 0 = 2 * Real.pi * ψ 0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    have hD1c : Continuous D1 := hD1_diff.continuous
    have hD2c : Continuous D2 := hD2_diff.continuous
    have hgr_cont : Continuous (fun p : ℝ × ℝ => gr p.1 p.2) := by
      have hP_cont2 : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := by dsimp [P]; fun_prop
      dsimp [gr]; fun_prop
    obtain ⟨B1, hB1⟩ := (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) R) (t := Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn
      (hψ.continuous.comp (by dsimp [P]; fun_prop : Continuous fun p : ℝ × ℝ => P p.1 p.2)).continuousOn
    obtain ⟨B2, hB2⟩ := (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) R) (t := Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn
      hgr_cont.continuousOn
    obtain ⟨B3, hB3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B1 + B3 * B2) ?_ ?_
      (integrableOn_const (hs := by simp [Real.volume_Ioc])) ?_
    · refine Eventually.of_forall fun ε => ?_
      have hc : Continuous (fun θ => ψ (P ε θ) - Real.log ε * (ε * gr ε θ)) := by
        have hP_c : Continuous (fun θ => P ε θ) := by dsimp [P]; fun_prop
        have hgr_c : Continuous (fun θ => gr ε θ) := hgr_cont.comp (continuous_const.prodMk continuous_id)
        exact (hψ.continuous.comp hP_c).sub (continuous_const.mul (continuous_const.mul hgr_c))
      exact hc.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hR_pos] with ε hε
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun θ hθ => ?_)
      have hmem : (ε, θ) ∈ Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi :=
        ⟨⟨hε.1.le, hε.2.le⟩, Ioc_subset_Icc_self hθ⟩
      have h1 : ‖ψ (P ε θ)‖ ≤ B1 := hB1 (ε, θ) hmem
      have h2 : ‖gr ε θ‖ ≤ B2 := hB2 (ε, θ) hmem
      have h3 : ‖ε * Real.log ε‖ ≤ B3 := hB3 ε ⟨hε.1.le, hε.2.le⟩
      have hmul : Real.log ε * (ε * gr ε θ) = (ε * Real.log ε) * gr ε θ := by ring
      rw [hmul]
      calc ‖ψ (P ε θ) - (ε * Real.log ε) * gr ε θ‖
          ≤ ‖ψ (P ε θ)‖ + ‖(ε * Real.log ε) * gr ε θ‖ := norm_sub_le _ _
        _ = ‖ψ (P ε θ)‖ + ‖ε * Real.log ε‖ * ‖gr ε θ‖ := by rw [norm_mul]
        _ ≤ B1 + B3 * B2 := by gcongr; exact (norm_nonneg _).trans h3
    · refine Eventually.of_forall fun θ => ?_
      have h1 : Tendsto (fun ε : ℝ => ψ (P ε θ)) (𝓝[>] (0 : ℝ)) (𝓝 (ψ 0)) := by
        have hc : Continuous (fun ε : ℝ => ψ (P ε θ)) :=
          hψ.continuous.comp (by dsimp [P]; fun_prop)
        have h0 : P 0 θ = 0 := by simp [P]
        have hca := hc.continuousAt (x := (0 : ℝ))
        rw [ContinuousAt, h0] at hca
        exact hca.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ => (ε * Real.log ε) * gr ε θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => (ε * Real.log ε) * gr ε θ) :=
          Real.continuous_mul_log.mul (hgr_cont.comp (continuous_id.prodMk continuous_const))
        have hca := hc.continuousAt (x := (0 : ℝ))
        rw [ContinuousAt, zero_mul, zero_mul] at hca
        exact hca.mono_left nhdsWithin_le_nhds
      have h3 := h1.sub h2
      rw [sub_zero] at h3
      exact h3.congr fun ε => by ring
  have heq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ p in Ioc ε R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (Real.log ‖Complex.polarCoord.symm p‖ * lap2D ψ (Complex.polarCoord.symm p)) =
      ∫ θ in (-Real.pi)..Real.pi, (ψ (P ε θ) - Real.log ε * (ε * gr ε θ)) := by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with ε hε
    exact hε_eq ε hε.1 hε.2
  exact tendsto_nhds_unique (hLHS_tend.congr' heq_ev) hRHS_tend

lemma integral_log_sub_mul_lap2D (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ⊤ ψ) (hsupp : HasCompactSupport ψ)
    (y₀ : ℂ) :
    ∫ y : ℂ, Real.log ‖y - y₀‖ * lap2D ψ y = 2 * Real.pi * ψ y₀ := by
  let ψ' : ℂ → ℝ := fun y => ψ (y + y₀)
  have hψ' : ContDiff ℝ ⊤ ψ' := hψ.comp (contDiff_id.add contDiff_const)
  have hsupp' : HasCompactSupport ψ' := hsupp.comp_homeomorph (Homeomorph.addRight y₀)
  have hlap' : ∀ y : ℂ, lap2D ψ' y = lap2D ψ (y + y₀) := by
    intro y
    unfold lap2D ψ'
    congr 1
    · congr 1; ext t; congr 1; ring
    · congr 1; ext t; congr 1; ring
  have h := integral_log_mul_lap2D ψ' hψ' hsupp'
  simp_rw [hlap'] at h
  rw [← integral_add_right_eq_self (fun y => Real.log ‖y - y₀‖ * lap2D ψ y) y₀]
  simpa [ψ'] using h

lemma per_form_laplacian_identity {n : ℕ} (L : AffineForm n) (hL : normSqForm L = 1)
    (φ : Chart n → ℝ) (hφ : ContDiff ℝ ⊤ φ) (hsupp : HasCompactSupport φ) :
    ∫ z : Chart n, Real.log ‖evaluate L z‖ * verticalLaplacian φ z =
      if L.2.2 = 0 then 0 else
        2 * Real.pi * ∫ x : Fin n → ℂ, φ (x, -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2) := by
  have hvlap_eq : ∀ z : Chart n, verticalLaplacian φ z = lap2D (fun y => φ (z.1, y)) z.2 := fun _ => rfl
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Chart n)
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  set B_x : Set (Fin n → ℂ) := Set.pi univ (fun _ => closedBall (0 : ℂ) R)
  set B_y : Set ℂ := closedBall (0 : ℂ) R
  have hsupp_B : ∀ z : Chart n, z ∉ B_x ×ˢ B_y → verticalLaplacian φ z = 0 := by
    intro z hz
    have hnot : z ∉ tsupport φ := by
      intro hm
      have h1 := mem_closedBall_zero_iff.mp (hR₀ hm)
      apply hz
      refine ⟨fun i _ => mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
      · have := (norm_le_pi_norm z.1 i).trans ((le_max_left _ _).trans h1)
        linarith [le_max_left R₀ 0]
      · have := (le_max_right ‖z.1‖ ‖z.2‖).trans h1
        linarith [le_max_left R₀ 0]
    have hev : φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne; exact hw (subset_tsupport φ (Function.mem_support.mpr hne))
    have h1 : (fun t : ℝ => φ (z.1, z.2 + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hc : ContinuousAt (fun t : ℝ => (z.1, z.2 + (t : ℂ))) 0 := by fun_prop
      have h0 : (z.1, z.2 + ((0 : ℝ) : ℂ)) = z := by ext <;> simp
      have ht : Tendsto (fun t : ℝ => (z.1, z.2 + (t : ℂ))) (𝓝 0) (𝓝 z) := by
        simpa [h0] using hc.tendsto
      exact ht.eventually hev
    have h2 : (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hc : ContinuousAt (fun t : ℝ => (z.1, z.2 + (t : ℂ) * Complex.I)) 0 := by fun_prop
      have h0 : (z.1, z.2 + ((0 : ℝ) : ℂ) * Complex.I) = z := by ext <;> simp
      have ht : Tendsto (fun t : ℝ => (z.1, z.2 + (t : ℂ) * Complex.I)) (𝓝 0) (𝓝 z) := by
        simpa [h0] using hc.tendsto
      exact ht.eventually hev
    unfold verticalLaplacian
    rw [h1.iteratedDeriv_eq 2, h2.iteratedDeriv_eq 2]
    simp
  have hvlap_cont : Continuous (verticalLaplacian φ) := by
    have h1 : ∀ z : Chart n, verticalLaplacian φ z =
        fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, 1)) z (0, 1) +
        fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, Complex.I)) z (0, Complex.I) := by
      intro z
      have hline : ∀ v : ℂ, iteratedDeriv 2 (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * v)) 0 =
          fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, v)) z (0, v) := by
        intro v
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd : deriv (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * v)) =
            fun t : ℝ => fderiv ℝ φ (z.1, z.2 + (t : ℂ) * v) (0, v) := by
          ext t
          have hg : HasDerivAt (fun s : ℝ => (z.1, z.2 + (s : ℂ) * v)) ((0 : Fin n → ℂ), v) t := by
            refine (hasDerivAt_const t z.1).prodMk ?_
            have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z.2
            simpa using this
          exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hg |>.deriv
        rw [hd]
        have hg : HasDerivAt (fun s : ℝ => (z.1, z.2 + (s : ℂ) * v)) ((0 : Fin n → ℂ), v) 0 := by
          refine (hasDerivAt_const 0 z.1).prodMk ?_
          have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z.2
          simpa using this
        have hf : Differentiable ℝ (fun w : Chart n => fderiv ℝ φ w (0, v)) :=
          (contDiff_fderiv_apply hφ (0, v)).differentiable (by simp)
        simpa [Function.comp_def] using (hf _).hasFDerivAt.comp_hasDerivAt 0 hg |>.deriv
      unfold verticalLaplacian
      have h1' := hline 1
      simp only [mul_one] at h1'
      rw [h1', hline Complex.I]
    have heq : verticalLaplacian φ = fun z =>
        fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, 1)) z (0, 1) +
        fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, Complex.I)) z (0, Complex.I) := funext h1
    rw [heq]
    exact (contDiff_fderiv_apply (contDiff_fderiv_apply hφ (0, 1)) (0, 1)).continuous.add
      (contDiff_fderiv_apply (contDiff_fderiv_apply hφ (0, Complex.I)) (0, Complex.I)).continuous
  have hvlap_supp : HasCompactSupport (verticalLaplacian φ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart n) R)
      (by
        intro z hz
        by_contra hnot
        have : z ∉ B_x ×ˢ B_y := by
          intro hm; apply hnot
          rw [mem_closedBall_zero_iff]
          refine max_le ?_ (mem_closedBall_zero_iff.mp hm.2)
          rw [pi_norm_le_iff_of_nonneg hR_pos.le]
          exact fun i => mem_closedBall_zero_iff.mp (hm.1 i (mem_univ i))
        exact hz (hsupp_B z this))
  obtain ⟨Cφ, hCφ⟩ := hvlap_supp.exists_bound_of_continuous hvlap_cont
  obtain ⟨M, _, hM⟩ := uniform_lintegral_abs_log_evaluate n R hR_pos
  have hint_z : Integrable (fun z : Chart n => Real.log ‖evaluate L z‖ * verticalLaplacian φ z) volume := by
    have hlog_int : IntegrableOn (fun z : Chart n => |Real.log ‖evaluate L z‖|) (B_x ×ˢ B_y) volume := by
      refine ⟨(Real.measurable_log.comp (measurable_norm.comp ?_)).abs.aestronglyMeasurable, ?_⟩
      · exact (measurable_const.add (Finset.measurable_sum _ fun i _ =>
          measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).add
          (measurable_const.mul measurable_snd)
      · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)]
        exact lt_of_le_of_lt (hM L hL) ENNReal.ofReal_lt_top
    have hdom : Integrable (fun z : Chart n => (B_x ×ˢ B_y).indicator (fun z => Cφ * |Real.log ‖evaluate L z‖|) z) volume :=
      IntegrableOn.integrable_indicator (hlog_int.const_mul Cφ) ((MeasurableSet.univ_pi fun _ => measurableSet_closedBall).prod measurableSet_closedBall)
    refine hdom.mono' ((Real.measurable_log.comp (measurable_norm.comp ?_)).mul hvlap_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    · exact (measurable_const.add (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).add
        (measurable_const.mul measurable_snd)
    · by_cases hz : z ∈ B_x ×ˢ B_y
      · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCφ z) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hz, hsupp_B z hz, mul_zero, norm_zero]
  rw [Measure.volume_eq_prod, integral_prod _ hint_z]
  have hslice_smooth : ∀ x : Fin n → ℂ, ContDiff ℝ ⊤ (fun y : ℂ => φ (x, y)) := fun x =>
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hslice_supp : ∀ x : Fin n → ℂ, HasCompactSupport (fun y : ℂ => φ (x, y)) := by
    intro x
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) ?_
    intro y hy
    by_contra hnot
    have hmem : (x, y) ∈ tsupport φ := subset_tsupport φ hy
    have h1 := mem_closedBall_zero_iff.mp (hR₀ hmem)
    have h2 : ‖y‖ ≤ R₀ := (le_max_right ‖x‖ ‖y‖).trans h1
    exact hnot (mem_closedBall_zero_iff.mpr (by linarith [le_max_left R₀ 0]))
  split_ifs with hL22
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hev : ∀ y : ℂ, evaluate L (x, y) = L.1 + ∑ i, L.2.1 i * x i := by
      intro y; unfold evaluate; rw [hL22, zero_mul, add_zero]
    simp_rw [hev, hvlap_eq, integral_const_mul,
      integral_lap2D_eq_zero _ (hslice_smooth x) (hslice_supp x), mul_zero]
    rfl
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    set y₀ : ℂ := -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2
    have hpt : ∀ᵐ y ∂volume,
        Real.log ‖evaluate L (x, y)‖ * verticalLaplacian φ (x, y) =
          Real.log ‖L.2.2‖ * lap2D (fun y => φ (x, y)) y +
          Real.log ‖y - y₀‖ * lap2D (fun y => φ (x, y)) y := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y₀)] with y hy
      have hy0 : y - y₀ ≠ 0 := sub_ne_zero.mpr hy
      have hev : evaluate L (x, y) = L.2.2 * (y - y₀) := by
        unfold evaluate; dsimp [y₀]; field_simp; ring
      rw [hev, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hL22) (norm_ne_zero_iff.mpr hy0),
        add_mul, hvlap_eq]
    dsimp only
    rw [integral_congr_ae hpt]
    have hlap_int : Integrable (fun y : ℂ => lap2D (fun y => φ (x, y)) y) volume :=
      (continuous_lap2D _ (hslice_smooth x)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hslice_supp x).isCompact
          ((subset_tsupport _).trans (lap2D_support_subset _ (hslice_smooth x))))
    have hlog_lap_int : Integrable (fun y : ℂ => Real.log ‖y - y₀‖ * lap2D (fun y => φ (x, y)) y) volume := by
      have hψ := hslice_smooth x
      have hsupp_x := hslice_supp x
      have hlap_c := continuous_lap2D _ hψ
      have hlap_s := HasCompactSupport.of_support_subset_isCompact hsupp_x.isCompact
        ((subset_tsupport _).trans (lap2D_support_subset _ hψ))
      obtain ⟨C, hC⟩ := hlap_s.exists_bound_of_continuous hlap_c
      obtain ⟨r, hr⟩ := hlap_s.isCompact.isBounded.subset_closedBall (0 : ℂ)
      have hdom : Integrable (fun y : ℂ => (closedBall (0 : ℂ) (max r 0 + 1)).indicator
          (fun w => C * |Real.log ‖w - y₀‖|) y) volume := by
        have h1 : IntegrableOn (fun w : ℂ => |Real.log ‖w - y₀‖|) (closedBall (0 : ℂ) (max r 0 + 1)) volume := by
          have hsub : (fun w : ℂ => w - y₀) '' closedBall (0 : ℂ) (max r 0 + 1) ⊆
              closedBall (0 : ℂ) (max r 0 + 1 + ‖y₀‖) := by
            rintro _ ⟨w, hw, rfl⟩
            rw [mem_closedBall_zero_iff] at hw ⊢
            exact (norm_sub_le w y₀).trans (add_le_add hw le_rfl)
          have hpre : (fun w : ℂ => w - y₀) '' closedBall (0 : ℂ) (max r 0 + 1) =
              (fun w : ℂ => w + y₀) ⁻¹' closedBall (0 : ℂ) (max r 0 + 1) := by
            ext w; simp only [mem_image, mem_preimage]
            exact ⟨fun ⟨y, hy, h⟩ => by subst h; simpa using hy, fun hw => ⟨w + y₀, hw, by simp⟩⟩
          have h2 := (integrableOn_abs_log_norm_closedBall (max r 0 + 1 + ‖y₀‖)).mono_set hsub
          rw [hpre] at h2
          rw [← integrable_indicator_iff measurableSet_closedBall]
          have h3 := (integrable_indicator_iff (measurableSet_closedBall.preimage (measurable_add_const y₀))).mpr h2
          refine (h3.comp_sub_right y₀).congr (Eventually.of_forall fun w => ?_)
          dsimp only
          by_cases hw : w ∈ closedBall (0 : ℂ) (max r 0 + 1)
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (by simpa using hw)]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (by simpa using hw)]
        exact IntegrableOn.integrable_indicator (h1.const_mul C) measurableSet_closedBall
      refine hdom.mono' ((Real.measurable_log.comp (measurable_id.sub measurable_const).norm).mul hlap_c.measurable).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ closedBall (0 : ℂ) (max r 0 + 1)
      · rw [Set.indicator_of_mem hy, norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC y) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        have hnot : y ∉ tsupport (lap2D (fun y => φ (x, y))) := by
          intro hm
          have h1 := mem_closedBall_zero_iff.mp (hr hm)
          exact hy (mem_closedBall_zero_iff.mpr (by linarith [le_max_left r 0]))
        have h0 : lap2D (fun y => φ (x, y)) y = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.mpr hne))
        rw [h0, mul_zero, norm_zero]
    rw [integral_add (hlap_int.const_mul _) hlog_lap_int, integral_const_mul,
      integral_lap2D_eq_zero _ (hslice_smooth x) (hslice_supp x), mul_zero, zero_add,
      integral_log_sub_mul_lap2D _ (hslice_smooth x) (hslice_supp x) y₀]

lemma part1 (n : ℕ) (ν : Measure (AffineForm n)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ L ∂ν, normSqForm L = 1) :
    LocallyIntegrable (logPotential ν) volume ∧
    ∀ (φ : Chart n → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      normalAction ν φ =
        (2 * Real.pi)⁻¹ * ∫ z, logPotential ν z * verticalLaplacian φ z := by
  have hmeas_ev : Measurable (fun p : AffineForm n × Chart n => Real.log ‖evaluate p.1 p.2‖) := by
    refine Real.measurable_log.comp (measurable_norm.comp ?_)
    exact ((measurable_fst.comp measurable_fst).add
      (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))).add
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).mul (measurable_snd.comp measurable_snd))
  have hint_box : ∀ R : ℝ, 0 < R →
      Integrable (fun p : AffineForm n × Chart n => Real.log ‖evaluate p.1 p.2‖)
        (ν.prod (volume.restrict ((Set.pi univ (fun _ : Fin n => closedBall (0 : ℂ) R)) ×ˢ closedBall (0 : ℂ) R))) := by
    intro R hR
    obtain ⟨M, hM0, hM⟩ := uniform_lintegral_abs_log_evaluate n R hR
    refine ⟨hmeas_ev.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hprod := lintegral_prod (μ := ν)
      (ν := volume.restrict ((Set.pi univ (fun _ : Fin n => closedBall (0 : ℂ) R)) ×ˢ closedBall (0 : ℂ) R))
      (f := fun p : AffineForm n × Chart n => ENNReal.ofReal ‖Real.log ‖evaluate p.1 p.2‖‖)
      (hmeas_ev.norm.ennreal_ofReal.aemeasurable)
    rw [hprod]
    calc ∫⁻ L, (∫⁻ z in (Set.pi univ (fun _ : Fin n => closedBall (0 : ℂ) R)) ×ˢ closedBall (0 : ℂ) R,
            ENNReal.ofReal ‖Real.log ‖evaluate L z‖‖) ∂ν
        ≤ ∫⁻ _L, ENNReal.ofReal M ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hν] with L hL
          simpa [Real.norm_eq_abs] using hM L hL
      _ = ENNReal.ofReal M := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Chart n)
    set R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by positivity
    have hsub : K ⊆ (Set.pi univ (fun _ : Fin n => closedBall (0 : ℂ) R)) ×ˢ closedBall (0 : ℂ) R := by
      intro z hz
      have h1 := mem_closedBall_zero_iff.mp (hR₀ hz)
      refine ⟨fun i _ => mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
      · have := (norm_le_pi_norm z.1 i).trans ((le_max_left _ _).trans h1)
        linarith [le_max_left R₀ 0]
      · have := (le_max_right ‖z.1‖ ‖z.2‖).trans h1
        linarith [le_max_left R₀ 0]
    exact IntegrableOn.mono_set (hint_box R hR_pos).integral_prod_right hsub
  · intro φ hφ hsupp
    obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Chart n)
    set R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by positivity
    set B : Set (Chart n) := (Set.pi univ (fun _ : Fin n => closedBall (0 : ℂ) R)) ×ˢ closedBall (0 : ℂ) R
    have hB_meas : MeasurableSet B :=
      (MeasurableSet.univ_pi fun _ => measurableSet_closedBall).prod measurableSet_closedBall
    have hsupp_B : ∀ z : Chart n, z ∉ B → verticalLaplacian φ z = 0 := by
      intro z hz
      have hnot : z ∉ tsupport φ := by
        intro hm
        have h1 := mem_closedBall_zero_iff.mp (hR₀ hm)
        apply hz
        refine ⟨fun i _ => mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
        · have := (norm_le_pi_norm z.1 i).trans ((le_max_left _ _).trans h1)
          linarith [le_max_left R₀ 0]
        · have := (le_max_right ‖z.1‖ ‖z.2‖).trans h1
          linarith [le_max_left R₀ 0]
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
        by_contra hne; exact hw (subset_tsupport φ (Function.mem_support.mpr hne))
      have h1 : (fun t : ℝ => φ (z.1, z.2 + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        have hc : ContinuousAt (fun t : ℝ => (z.1, z.2 + (t : ℂ))) 0 := by fun_prop
        have h0 : (z.1, z.2 + ((0 : ℝ) : ℂ)) = z := by ext <;> simp
        have ht : Tendsto (fun t : ℝ => (z.1, z.2 + (t : ℂ))) (𝓝 0) (𝓝 z) := by
          simpa [h0] using hc.tendsto
        exact ht.eventually hev
      have h2 : (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        have hc : ContinuousAt (fun t : ℝ => (z.1, z.2 + (t : ℂ) * Complex.I)) 0 := by fun_prop
        have h0 : (z.1, z.2 + ((0 : ℝ) : ℂ) * Complex.I) = z := by ext <;> simp
        have ht : Tendsto (fun t : ℝ => (z.1, z.2 + (t : ℂ) * Complex.I)) (𝓝 0) (𝓝 z) := by
          simpa [h0] using hc.tendsto
        exact ht.eventually hev
      unfold verticalLaplacian
      rw [h1.iteratedDeriv_eq 2, h2.iteratedDeriv_eq 2]; simp
    have hvlap_cont : Continuous (verticalLaplacian φ) := by
      have h1 : ∀ z : Chart n, verticalLaplacian φ z =
          fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, 1)) z (0, 1) +
          fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, Complex.I)) z (0, Complex.I) := by
        intro z
        have hline : ∀ v : ℂ, iteratedDeriv 2 (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * v)) 0 =
            fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, v)) z (0, v) := by
          intro v
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hd : deriv (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * v)) =
              fun t : ℝ => fderiv ℝ φ (z.1, z.2 + (t : ℂ) * v) (0, v) := by
            ext t
            have hg : HasDerivAt (fun s : ℝ => (z.1, z.2 + (s : ℂ) * v)) ((0 : Fin n → ℂ), v) t := by
              refine (hasDerivAt_const t z.1).prodMk ?_
              have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z.2
              simpa using this
            exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hg |>.deriv
          rw [hd]
          have hg : HasDerivAt (fun s : ℝ => (z.1, z.2 + (s : ℂ) * v)) ((0 : Fin n → ℂ), v) 0 := by
            refine (hasDerivAt_const 0 z.1).prodMk ?_
            have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z.2
            simpa using this
          have hf : Differentiable ℝ (fun w : Chart n => fderiv ℝ φ w (0, v)) :=
            (contDiff_fderiv_apply hφ (0, v)).differentiable (by simp)
          simpa [Function.comp_def] using (hf _).hasFDerivAt.comp_hasDerivAt 0 hg |>.deriv
        unfold verticalLaplacian
        have h1' := hline 1
        simp only [mul_one] at h1'
        rw [h1', hline Complex.I]
      have heq : verticalLaplacian φ = fun z =>
          fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, 1)) z (0, 1) +
          fderiv ℝ (fun w : Chart n => fderiv ℝ φ w (0, Complex.I)) z (0, Complex.I) := funext h1
      rw [heq]
      exact (contDiff_fderiv_apply (contDiff_fderiv_apply hφ (0, 1)) (0, 1)).continuous.add
        (contDiff_fderiv_apply (contDiff_fderiv_apply hφ (0, Complex.I)) (0, Complex.I)).continuous
    have hvlap_supp : HasCompactSupport (verticalLaplacian φ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart n) R)
        (fun z hz => by
          by_contra hnot
          have : z ∉ B := by
            intro hm; apply hnot
            rw [mem_closedBall_zero_iff]
            refine max_le ?_ (mem_closedBall_zero_iff.mp hm.2)
            rw [pi_norm_le_iff_of_nonneg hR_pos.le]
            exact fun i => mem_closedBall_zero_iff.mp (hm.1 i (mem_univ i))
          exact hz (hsupp_B z this))
    obtain ⟨Cφ, hCφ⟩ := hvlap_supp.exists_bound_of_continuous hvlap_cont
    have hint_prod : Integrable
        (fun p : AffineForm n × Chart n => Real.log ‖evaluate p.1 p.2‖ * verticalLaplacian φ p.2)
        (ν.prod volume) := by
      have hdom_B := (hint_box R hR_pos).norm.const_mul Cφ
      have hdom : Integrable (fun p : AffineForm n × Chart n =>
          ((univ : Set (AffineForm n)) ×ˢ B).indicator
            (fun p => Cφ * ‖Real.log ‖evaluate p.1 p.2‖‖) p) (ν.prod volume) := by
        rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict] at hdom_B
        exact IntegrableOn.integrable_indicator hdom_B (MeasurableSet.univ.prod hB_meas)
      refine hdom.mono' (hmeas_ev.mul (hvlap_cont.measurable.comp measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      by_cases hp : p.2 ∈ B
      · have hpmem : p ∈ (univ : Set (AffineForm n)) ×ˢ B := ⟨mem_univ _, hp⟩
        rw [Set.indicator_of_mem hpmem, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCφ p.2) (norm_nonneg _)
      · rw [Set.indicator_of_notMem (fun h => hp h.2), hsupp_B p.2 hp, mul_zero, norm_zero]
    have hswap : ∫ z : Chart n, logPotential ν z * verticalLaplacian φ z =
        ∫ L : AffineForm n, (∫ z : Chart n, Real.log ‖evaluate L z‖ * verticalLaplacian φ z) ∂ν := by
      have h1 : ∀ z : Chart n, logPotential ν z * verticalLaplacian φ z =
          ∫ L : AffineForm n, Real.log ‖evaluate L z‖ * verticalLaplacian φ z ∂ν := by
        intro z; unfold logPotential; rw [integral_mul_const]
      simp_rw [h1]
      exact (integral_integral_swap (f := fun L z => Real.log ‖evaluate L z‖ * verticalLaplacian φ z) hint_prod).symm
    rw [hswap]
    have hae : ∀ᵐ L ∂ν,
        (∫ z : Chart n, Real.log ‖evaluate L z‖ * verticalLaplacian φ z) =
          if L.2.2 = 0 then 0 else
            2 * Real.pi * ∫ x : Fin n → ℂ, φ (x, -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2) := by
      filter_upwards [hν] with L hL
      exact per_form_laplacian_identity L hL φ hφ hsupp
    rw [integral_congr_ae hae, ← integral_const_mul]
    unfold normalAction
    refine integral_congr_ae (Eventually.of_forall fun L => ?_)
    dsimp only
    split_ifs with hL22
    · rw [mul_zero]
    · rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

end OMA.P_mo_298331

theorem OMA.solution : type_of% @OMA.S_mo_298331.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ν _ hν
    exact OMA.P_mo_298331.part1 n ν hν
  · exact OMA.P_mo_298331.isProbabilityMeasure_parameterLaw
  · exact OMA.P_mo_298331.normalAction_secantLaw
  · exact OMA.P_mo_298331.conicNormalMeasure_eq
  · exact OMA.P_mo_298331.conicTangentMeasure_eq
  · exact OMA.P_mo_298331.conicNormalDensity_asymp
  · exact OMA.P_mo_298331.conicTangentDensity_tendsto
