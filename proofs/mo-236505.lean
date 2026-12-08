import OMAStatements.S_mo_236505

open OMA.S_mo_236505

namespace OMA.P_mo_236505

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

private lemma isProb_restrict_Ioc (c : ℝ) :
    IsProbabilityMeasure (volume.restrict (Ioc c (c + 1))) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private lemma integral_id_restrict_Ioc (c : ℝ) :
    ∫ x, x ∂(volume.restrict (Ioc c (c + 1))) = c + 1 / 2 := by
  rw [← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
  rw [integral_id]
  ring

private lemma integral_sq_restrict_Ioc (c : ℝ) :
    ∫ x, x ^ 2 ∂(volume.restrict (Ioc c (c + 1))) = c ^ 2 + c + 1 / 3 := by
  rw [← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
  rw [integral_pow]
  ring

private lemma binary_entropy_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * Real.log (1 - p)⁻¹ + p * Real.log p⁻¹ ≤ 3 * Real.sqrt p := by
  have h1p : 0 < 1 - p := by linarith
  have h1 : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
    have hlog : Real.log (1 - p)⁻¹ ≤ (1 - p)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
    calc (1 - p) * Real.log (1 - p)⁻¹
        ≤ (1 - p) * ((1 - p)⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog h1p.le
      _ = p := by field_simp; ring
  have h2 : p ≤ Real.sqrt p := by
    have hsq : p ^ 2 ≤ p := by nlinarith
    have hle : Real.sqrt (p ^ 2) ≤ Real.sqrt p := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hp0.le] at hle
  have h3 : p * Real.log p⁻¹ ≤ 2 * Real.sqrt p := by
    have hsq_inv : p⁻¹ = (Real.sqrt p⁻¹) ^ 2 := (Real.sq_sqrt (inv_pos.mpr hp0).le).symm
    have hlog_eq : Real.log p⁻¹ = 2 * Real.log (Real.sqrt p⁻¹) := by
      conv_lhs => rw [hsq_inv]
      rw [Real.log_pow]
      ring
    have hlog_le : Real.log (Real.sqrt p⁻¹) ≤ Real.sqrt p⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hp0))
    have hmul : p * Real.sqrt p⁻¹ = Real.sqrt p := by
      rw [Real.sqrt_inv]
      have hne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      calc p * (Real.sqrt p)⁻¹
          = (Real.sqrt p * Real.sqrt p) * (Real.sqrt p)⁻¹ := by rw [Real.mul_self_sqrt hp0.le]
        _ = Real.sqrt p := by field_simp
    calc p * Real.log p⁻¹
        = 2 * (p * Real.log (Real.sqrt p⁻¹)) := by rw [hlog_eq]; ring
      _ ≤ 2 * (p * (Real.sqrt p⁻¹ - 1)) := by nlinarith
      _ ≤ 2 * (p * Real.sqrt p⁻¹) := by nlinarith
      _ = 2 * Real.sqrt p := by rw [hmul]
  linarith

end OMA.P_mo_236505

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  open MeasureTheory ProbabilityTheory InformationTheory Set in
  open scoped ENNReal Classical in
  intro ε hε
  let p : ℝ := min (1 / 2) ((ε / 4) ^ 2)
  have hp0 : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_half : p ≤ 1 / 2 := min_le_left _ _
  have hp1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have hp_eps : p ≤ (ε / 4) ^ 2 := min_le_right _ _
  let L : ℝ := max 2 (1 / (ε * p * (1 - p)) + 1)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_big : 1 / (ε * p * (1 - p)) < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let A : Set ℝ := Ioc 0 1
  let B : Set ℝ := Ioc L (L + 1)
  have hAm : MeasurableSet A := measurableSet_Ioc
  have hBm : MeasurableSet B := measurableSet_Ioc
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have h1 : x ≤ 1 := hxA.2
    have h2 : L < x := hxB.1
    linarith
  let μ₁ : Measure ℝ := volume.restrict A
  let μ₂ : Measure ℝ := volume.restrict B
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    have hA : A = Ioc (0 : ℝ) (0 + 1) := by simp [A]
    simpa [μ₁, hA] using OMA.P_mo_236505.isProb_restrict_Ioc 0
  have hμ₂_prob : IsProbabilityMeasure μ₂ := OMA.P_mo_236505.isProb_restrict_Ioc L
  let a : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  let b : ℝ≥0∞ := ENNReal.ofReal p
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr h1p0).ne'
  have ha_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hb_top : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hab : a + b = 1 := by
    rw [← ENNReal.ofReal_add h1p0.le hp0.le]
    norm_num
  let P : Measure (ℝ × ℝ) := a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂)
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp [P, hab]
  have hμ₁_ac : μ₁ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hμ₂_ac : μ₂ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hP_ac : P ≪ volume := by
    rw [Measure.volume_eq_prod]
    exact ((hμ₁_ac.prod hμ₁_ac).smul_left a).add_left ((hμ₂_ac.prod hμ₂_ac).smul_left b)
  have hae_AA : ∀ᵐ x ∂(μ₁.prod μ₁), x ∈ A ×ˢ A := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hAm.prod hAm)
  have hae_BB : ∀ᵐ x ∂(μ₂.prod μ₂), x ∈ B ×ˢ B := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hBm.prod hBm)
  have hae_AB : ∀ᵐ x ∂(μ₁.prod μ₂), x ∈ A ×ˢ B := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hAm.prod hBm)
  have hae_BA : ∀ᵐ x ∂(μ₂.prod μ₁), x ∈ B ×ˢ A := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hBm.prod hAm)
  have hfst_memLp : MemLp Prod.fst 2 P := by
    refine MemLp.of_bound continuous_fst.aestronglyMeasurable (L + 1) ?_
    rw [ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ a
      filter_upwards [hae_AA] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hx.1.1]
      linarith [hx.1.2]
    · refine Measure.ae_smul_measure ?_ b
      filter_upwards [hae_BB] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hx.1.1] : 0 < x.1)]
      exact hx.1.2
  have hsnd_memLp : MemLp Prod.snd 2 P := by
    refine MemLp.of_bound continuous_snd.aestronglyMeasurable (L + 1) ?_
    rw [ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ a
      filter_upwards [hae_AA] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hx.2.1]
      linarith [hx.2.2]
    · refine Measure.ae_smul_measure ?_ b
      filter_upwards [hae_BB] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hx.2.1] : 0 < x.2)]
      exact hx.2.2
  have hμ₁_int_id : ∫ x, x ∂μ₁ = 1 / 2 := by
    have hA : A = Ioc (0 : ℝ) (0 + 1) := by simp [A]
    simpa [μ₁, hA] using OMA.P_mo_236505.integral_id_restrict_Ioc 0
  have hμ₂_int_id : ∫ x, x ∂μ₂ = L + 1 / 2 := OMA.P_mo_236505.integral_id_restrict_Ioc L
  have hμ₁_int_sq : ∫ x, x ^ 2 ∂μ₁ = 1 / 3 := by
    have hA : A = Ioc (0 : ℝ) (0 + 1) := by simp [A]
    simpa [μ₁, hA] using OMA.P_mo_236505.integral_sq_restrict_Ioc 0
  have hμ₂_int_sq : ∫ x, x ^ 2 ∂μ₂ = L ^ 2 + L + 1 / 3 :=
    OMA.P_mo_236505.integral_sq_restrict_Ioc L
  have hint_fst_1 : Integrable Prod.fst (μ₁.prod μ₁) := by
    refine Integrable.of_bound continuous_fst.aestronglyMeasurable 1 ?_
    filter_upwards [hae_AA] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1.1]
    exact hx.1.2
  have hint_fst_2 : Integrable Prod.fst (μ₂.prod μ₂) := by
    refine Integrable.of_bound continuous_fst.aestronglyMeasurable (L + 1) ?_
    filter_upwards [hae_BB] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [hx.1.1] : 0 < x.1)]
    exact hx.1.2
  have hint_snd_1 : Integrable Prod.snd (μ₁.prod μ₁) := by
    refine Integrable.of_bound continuous_snd.aestronglyMeasurable 1 ?_
    filter_upwards [hae_AA] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.2.1]
    exact hx.2.2
  have hint_snd_2 : Integrable Prod.snd (μ₂.prod μ₂) := by
    refine Integrable.of_bound continuous_snd.aestronglyMeasurable (L + 1) ?_
    filter_upwards [hae_BB] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [hx.2.1] : 0 < x.2)]
    exact hx.2.2
  have hint_mul_1 : Integrable (fun x : ℝ × ℝ => x.1 * x.2) (μ₁.prod μ₁) := by
    refine Integrable.of_bound (continuous_fst.mul continuous_snd).aestronglyMeasurable 1 ?_
    filter_upwards [hae_AA] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx.1.1 hx.2.1)]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hint_mul_2 : Integrable (fun x : ℝ × ℝ => x.1 * x.2) (μ₂.prod μ₂) := by
    refine Integrable.of_bound (continuous_fst.mul continuous_snd).aestronglyMeasurable
      ((L + 1) * (L + 1)) ?_
    filter_upwards [hae_BB] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith [hx.1.1]) (by linarith [hx.2.1]))]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hint_sq1_1 : Integrable (fun x : ℝ × ℝ => x.1 ^ 2) (μ₁.prod μ₁) := by
    refine Integrable.of_bound (continuous_fst.pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [hae_AA] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1.1, hx.1.2]
  have hint_sq1_2 : Integrable (fun x : ℝ × ℝ => x.1 ^ 2) (μ₂.prod μ₂) := by
    refine Integrable.of_bound (continuous_fst.pow 2).aestronglyMeasurable ((L + 1) ^ 2) ?_
    filter_upwards [hae_BB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1.1, hx.1.2]
  have hint_sq2_1 : Integrable (fun x : ℝ × ℝ => x.2 ^ 2) (μ₁.prod μ₁) := by
    refine Integrable.of_bound (continuous_snd.pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [hae_AA] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.2.1, hx.2.2]
  have hint_sq2_2 : Integrable (fun x : ℝ × ℝ => x.2 ^ 2) (μ₂.prod μ₂) := by
    refine Integrable.of_bound (continuous_snd.pow 2).aestronglyMeasurable ((L + 1) ^ 2) ?_
    filter_upwards [hae_BB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.2.1, hx.2.2]
  have hEX : ∫ x, x.1 ∂P = p * L + 1 / 2 := by
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [integral_add_measure (hint_fst_1.smul_measure ha_top) (hint_fst_2.smul_measure hb_top)]
    rw [integral_smul_measure, integral_smul_measure]
    rw [integral_prod _ hint_fst_1, integral_prod _ hint_fst_2]
    simp [a, b, ENNReal.toReal_ofReal h1p0.le, ENNReal.toReal_ofReal hp0.le,
      hμ₁_int_id, hμ₂_int_id]
    ring
  have hEY : ∫ x, x.2 ∂P = p * L + 1 / 2 := by
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [integral_add_measure (hint_snd_1.smul_measure ha_top) (hint_snd_2.smul_measure hb_top)]
    rw [integral_smul_measure, integral_smul_measure]
    rw [integral_prod _ hint_snd_1, integral_prod _ hint_snd_2]
    simp [a, b, ENNReal.toReal_ofReal h1p0.le, ENNReal.toReal_ofReal hp0.le,
      hμ₁_int_id, hμ₂_int_id]
    ring
  have hEXY : ∫ x : ℝ × ℝ, x.1 * x.2 ∂P = (1 - p) * (1 / 4) + p * (L + 1 / 2) ^ 2 := by
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [integral_add_measure (hint_mul_1.smul_measure ha_top) (hint_mul_2.smul_measure hb_top)]
    rw [integral_smul_measure, integral_smul_measure]
    rw [integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y),
      integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y)]
    simp [a, b, ENNReal.toReal_ofReal h1p0.le, ENNReal.toReal_ofReal hp0.le,
      hμ₁_int_id, hμ₂_int_id]
    ring
  have hEX2 : ∫ x, (Prod.fst ^ 2) x ∂P = p * L ^ 2 + p * L + 1 / 3 := by
    change ∫ x : ℝ × ℝ, x.1 ^ 2 ∂P = _
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [integral_add_measure (hint_sq1_1.smul_measure ha_top) (hint_sq1_2.smul_measure hb_top)]
    rw [integral_smul_measure, integral_smul_measure]
    rw [integral_prod _ hint_sq1_1, integral_prod _ hint_sq1_2]
    simp [a, b, ENNReal.toReal_ofReal h1p0.le, ENNReal.toReal_ofReal hp0.le,
      hμ₁_int_sq, hμ₂_int_sq]
    ring
  have hEY2 : ∫ x, (Prod.snd ^ 2) x ∂P = p * L ^ 2 + p * L + 1 / 3 := by
    change ∫ x : ℝ × ℝ, x.2 ^ 2 ∂P = _
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [integral_add_measure (hint_sq2_1.smul_measure ha_top) (hint_sq2_2.smul_measure hb_top)]
    rw [integral_smul_measure, integral_smul_measure]
    rw [integral_prod _ hint_sq2_1, integral_prod _ hint_sq2_2]
    simp [a, b, ENNReal.toReal_ofReal h1p0.le, ENNReal.toReal_ofReal hp0.le,
      hμ₁_int_sq, hμ₂_int_sq]
    ring
  have hcov : cov[Prod.fst, Prod.snd; P] = p * (1 - p) * L ^ 2 := by
    rw [covariance_eq_sub hfst_memLp hsnd_memLp]
    simp only [Pi.mul_apply]
    rw [hEXY, hEX, hEY]
    ring
  have hvarX : Var[Prod.fst; P] = p * (1 - p) * L ^ 2 + 1 / 12 := by
    rw [variance_eq_sub hfst_memLp, hEX2, hEX]
    ring
  have hvarY : Var[Prod.snd; P] = p * (1 - p) * L ^ 2 + 1 / 12 := by
    rw [variance_eq_sub hsnd_memLp, hEY2, hEY]
    ring
  have hcorr : 1 - ε < cov[Prod.fst, Prod.snd; P] /
      Real.sqrt (Var[Prod.fst; P] * Var[Prod.snd; P]) := by
    rw [hcov, hvarX, hvarY, Real.sqrt_mul_self (by positivity)]
    have hden : 0 < p * (1 - p) * L ^ 2 + 1 / 12 := by positivity
    rw [lt_div_iff₀ hden]
    have h1 : 1 < ε * p * (1 - p) * L := by
      have hpos : 0 < ε * p * (1 - p) := by positivity
      rw [div_lt_iff₀ hpos] at hL_big
      linarith
    have hL_sq : L ≤ L ^ 2 := by nlinarith
    have h2 : 1 < ε * p * (1 - p) * L ^ 2 := by
      calc 1 < ε * p * (1 - p) * L := h1
        _ ≤ ε * p * (1 - p) * L ^ 2 := by nlinarith [mul_pos (mul_pos hε hp0) h1p0]
    nlinarith
  have hmap_fst : P.map Prod.fst = a • μ₁ + b • μ₂ := by
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
    simp [Measure.map_fst_prod]
  have hmap_snd : P.map Prod.snd = a • μ₁ + b • μ₂ := by
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul]
    simp [Measure.map_snd_prod]
  let Q : Measure (ℝ × ℝ) := (P.map Prod.fst).prod (P.map Prod.snd)
  have hQ_eq : Q = (a * a) • (μ₁.prod μ₁) + (a * b) • (μ₁.prod μ₂) +
      ((b * a) • (μ₂.prod μ₁) + (b * b) • (μ₂.prod μ₂)) := by
    dsimp only [Q]
    rw [hmap_fst, hmap_snd, Measure.add_prod, Measure.prod_add, Measure.prod_add]
    simp [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm]
  have hQ_prob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    have : IsProbabilityMeasure (P.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have : IsProbabilityMeasure (P.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    infer_instance
  let g : ℝ × ℝ → ℝ≥0∞ := fun x =>
    if x ∈ A ×ˢ A then a⁻¹ else if x ∈ B ×ˢ B then b⁻¹ else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hAm.prod hAm) measurable_const
      (Measurable.ite (hBm.prod hBm) measurable_const measurable_const)
  have hPQ : P = Q.withDensity g := by
    ext s hs
    rw [withDensity_apply g hs, hQ_eq]
    simp only [Measure.restrict_add, Measure.restrict_smul]
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
    have hI1 : ∫⁻ x in s, g x ∂(μ₁.prod μ₁) = a⁻¹ * (μ₁.prod μ₁) s := by
      have hae : g =ᵐ[(μ₁.prod μ₁).restrict s] fun _ => a⁻¹ := by
        filter_upwards [ae_restrict_of_ae hae_AA] with x hx
        dsimp only [g]
        rw [if_pos hx]
      rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ]
    have hI2 : ∫⁻ x in s, g x ∂(μ₁.prod μ₂) = 0 := by
      have hae : g =ᵐ[(μ₁.prod μ₂).restrict s] fun _ => 0 := by
        filter_upwards [ae_restrict_of_ae hae_AB] with x hx
        have hnotA : x ∉ A ×ˢ A := fun h => hAB.le_bot ⟨h.2, hx.2⟩
        have hnotB : x ∉ B ×ˢ B := fun h => hAB.le_bot ⟨hx.1, h.1⟩
        dsimp only [g]
        rw [if_neg hnotA, if_neg hnotB]
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hI3 : ∫⁻ x in s, g x ∂(μ₂.prod μ₁) = 0 := by
      have hae : g =ᵐ[(μ₂.prod μ₁).restrict s] fun _ => 0 := by
        filter_upwards [ae_restrict_of_ae hae_BA] with x hx
        have hnotA : x ∉ A ×ˢ A := fun h => hAB.le_bot ⟨h.1, hx.1⟩
        have hnotB : x ∉ B ×ˢ B := fun h => hAB.le_bot ⟨hx.2, h.2⟩
        dsimp only [g]
        rw [if_neg hnotA, if_neg hnotB]
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hI4 : ∫⁻ x in s, g x ∂(μ₂.prod μ₂) = b⁻¹ * (μ₂.prod μ₂) s := by
      have hae : g =ᵐ[(μ₂.prod μ₂).restrict s] fun _ => b⁻¹ := by
        filter_upwards [ae_restrict_of_ae hae_BB] with x hx
        have hnotA : x ∉ A ×ˢ A := fun h => hAB.le_bot ⟨h.1, hx.1⟩
        dsimp only [g]
        rw [if_neg hnotA, if_pos hx]
      rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ]
    rw [hI1, hI2, hI3, hI4]
    simp only [mul_zero, add_zero, zero_add]
    have ha_mul : a * a * (a⁻¹ * (μ₁.prod μ₁) s) = a * (μ₁.prod μ₁) s := by
      calc a * a * (a⁻¹ * (μ₁.prod μ₁) s)
          = a * (a * a⁻¹) * (μ₁.prod μ₁) s := by ring
        _ = a * 1 * (μ₁.prod μ₁) s := by rw [ENNReal.mul_inv_cancel ha0 ha_top]
        _ = a * (μ₁.prod μ₁) s := by rw [mul_one]
    have hb_mul : b * b * (b⁻¹ * (μ₂.prod μ₂) s) = b * (μ₂.prod μ₂) s := by
      calc b * b * (b⁻¹ * (μ₂.prod μ₂) s)
          = b * (b * b⁻¹) * (μ₂.prod μ₂) s := by ring
        _ = b * 1 * (μ₂.prod μ₂) s := by rw [ENNReal.mul_inv_cancel hb0 hb_top]
        _ = b * (μ₂.prod μ₂) s := by rw [mul_one]
    rw [ha_mul, hb_mul]
    simp [P]
  have hP_ac_Q : P ≪ Q := hPQ ▸ withDensity_absolutelyContinuous Q g
  have hrn_Q : P.rnDeriv Q =ᵐ[Q] g := hPQ ▸ Measure.rnDeriv_withDensity Q hg_meas
  have hrn_P : P.rnDeriv Q =ᵐ[P] g := hP_ac_Q hrn_Q
  have hllr_P : llr P Q =ᵐ[P] fun x => Real.log (g x).toReal := by
    filter_upwards [hrn_P] with x hx
    simp [llr, hx]
  have hkl_eq : (klDiv P Q).toReal =
      (1 - p) * Real.log (1 - p)⁻¹ + p * Real.log p⁻¹ := by
    rw [toReal_klDiv_of_measure_eq hP_ac_Q (by simp)]
    rw [integral_congr_ae hllr_P]
    have hint1 : Integrable (fun x => Real.log (g x).toReal) (μ₁.prod μ₁) := by
      have hae : (fun x => Real.log (g x).toReal) =ᵐ[μ₁.prod μ₁]
          fun _ => Real.log (1 - p)⁻¹ := by
        filter_upwards [hae_AA] with x hx
        dsimp only [g]
        rw [if_pos hx, ENNReal.toReal_inv, ENNReal.toReal_ofReal h1p0.le]
      rw [integrable_congr hae]
      exact integrable_const _
    have hint2 : Integrable (fun x => Real.log (g x).toReal) (μ₂.prod μ₂) := by
      have hae : (fun x => Real.log (g x).toReal) =ᵐ[μ₂.prod μ₂]
          fun _ => Real.log p⁻¹ := by
        filter_upwards [hae_BB] with x hx
        have hnotA : x ∉ A ×ˢ A := fun h => hAB.le_bot ⟨h.1, hx.1⟩
        dsimp only [g]
        rw [if_neg hnotA, if_pos hx, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
      rw [integrable_congr hae]
      exact integrable_const _
    rw [show P = a • (μ₁.prod μ₁) + b • (μ₂.prod μ₂) from rfl]
    rw [integral_add_measure (hint1.smul_measure ha_top) (hint2.smul_measure hb_top)]
    rw [integral_smul_measure, integral_smul_measure]
    have hJ1 : ∫ x, Real.log (g x).toReal ∂(μ₁.prod μ₁) = Real.log (1 - p)⁻¹ := by
      have hae : (fun x => Real.log (g x).toReal) =ᵐ[μ₁.prod μ₁]
          fun _ => Real.log (1 - p)⁻¹ := by
        filter_upwards [hae_AA] with x hx
        dsimp only [g]
        rw [if_pos hx, ENNReal.toReal_inv, ENNReal.toReal_ofReal h1p0.le]
      rw [integral_congr_ae hae, integral_const]
      simp
    have hJ2 : ∫ x, Real.log (g x).toReal ∂(μ₂.prod μ₂) = Real.log p⁻¹ := by
      have hae : (fun x => Real.log (g x).toReal) =ᵐ[μ₂.prod μ₂]
          fun _ => Real.log p⁻¹ := by
        filter_upwards [hae_BB] with x hx
        have hnotA : x ∉ A ×ˢ A := fun h => hAB.le_bot ⟨h.1, hx.1⟩
        dsimp only [g]
        rw [if_neg hnotA, if_pos hx, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
      rw [integral_congr_ae hae, integral_const]
      simp
    rw [hJ1, hJ2]
    simp [a, b, ENNReal.toReal_ofReal h1p0.le, ENNReal.toReal_ofReal hp0.le]
  have hkl_lt : (klDiv P Q).toReal < ε := by
    rw [hkl_eq]
    have hsqrt : Real.sqrt p ≤ ε / 4 := by
      calc Real.sqrt p ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt hp_eps
        _ = ε / 4 := Real.sqrt_sq (by positivity)
    calc (1 - p) * Real.log (1 - p)⁻¹ + p * Real.log p⁻¹
        ≤ 3 * Real.sqrt p := OMA.P_mo_236505.binary_entropy_le hp0 hp1
      _ ≤ 3 * (ε / 4) := by linarith
      _ < ε := by linarith
  exact ⟨P, hP_prob, hP_ac, hfst_memLp, hsnd_memLp, hcorr, hkl_lt⟩
