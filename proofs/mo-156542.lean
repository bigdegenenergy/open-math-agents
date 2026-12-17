import OMAStatements.S_mo_156542

open MeasureTheory Set Filter OMA.S_mo_156542
open scoped ENNReal Topology

namespace OMA.P_mo_156542

local instance : SigmaFinite timeMeasure := by
  unfold timeMeasure
  infer_instance

private noncomputable def u (t : ℝ) : ℝ :=
  Real.log (1 - Real.log (min t 1))

private theorem u_meas : Measurable u := by
  unfold u
  fun_prop

private theorem u_eq_zero {t : ℝ} (ht : 1 ≤ t) : u t = 0 := by
  simp [u, min_eq_right ht]

/-- A bound that vanishes linearly when the two times approach each other. -/
private theorem logGap {t c : ℝ} (ht : 0 < t) (htc : t ≤ c) :
    Real.log (c / t) ≤ 4 * √(√(c / t)) * (1 - t / c) := by
  have hc := ht.trans_le htc
  have hratio : 1 ≤ c / t := (le_div_iff₀ ht).2 (by simpa)
  have hpos : 0 < c / t := div_pos hc ht
  let a := √(√(c / t))
  have ha : 1 ≤ a := by
    dsimp [a]
    calc
      1 = √(√(1 : ℝ)) := by simp
      _ ≤ _ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hratio)
  have ha2 : a ^ 2 = √(c / t) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ha4 : a ^ 4 = c / t := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, Real.sq_sqrt hpos.le]
  have hle : a ≤ a ^ 4 := by
    calc
      a = a * 1 ^ 3 := by ring
      _ ≤ a * a ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one ha _) (by linarith)
      _ = a ^ 4 := by ring
  have hle' : a * (t / c) ≤ 1 := by
    rw [ha4] at hle
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hc).2
    simpa using (le_div_iff₀ ht).1 hle
  have hlog : Real.log (c / t) = 4 * Real.log a := by
    dsimp [a]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hpos.le]
    ring
  rw [hlog]
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < a by linarith)]

private noncomputable def kernel (s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((u s - u t) ^ 2 / (s - t) ^ 2)

private noncomputable def coefficient (s : ℝ) : ℝ :=
  16 * √(min s 1) / (s ^ 2 * (1 - Real.log (min s 1)) ^ 2)

private theorem coefficient_nonneg (s : ℝ) : 0 ≤ coefficient s := by
  unfold coefficient
  positivity

private theorem kernel_bound {s t : ℝ} (ht : 0 < t) (htc : t < min s 1) :
    (u s - u t) ^ 2 / (s - t) ^ 2 ≤ coefficient s * (√t)⁻¹ := by
  let c := min s 1
  have hc : 0 < c := ht.trans htc
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcs : c ≤ s := min_le_left _ _
  have hts : t < s := htc.trans_le hcs
  have hs : 0 < s := ht.trans hts
  have hlogc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hlogtc : Real.log t ≤ Real.log c := Real.log_le_log ht htc.le
  have hb : 0 < 1 - Real.log c := by linarith
  have hd : 0 < 1 - Real.log t := by linarith
  have hu : u s = Real.log (1 - Real.log c) := rfl
  have hv : u t = Real.log (1 - Real.log t) := by
    rw [u, min_eq_left (htc.le.trans hc1)]
  have huv : 0 ≤ u t - u s := by
    rw [hu, hv]
    exact sub_nonneg.mpr (Real.log_le_log hb (by linarith))
  let a := √(√(c / t))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hratio : t / s ≤ t / c := by gcongr
  have hdiff : u t - u s ≤ 4 * a * ((s - t) / s) / (1 - Real.log c) := by
    calc
      u t - u s = Real.log ((1 - Real.log t) / (1 - Real.log c)) := by
        rw [hu, hv, Real.log_div hd.ne' hb.ne']
      _ ≤ (1 - Real.log t) / (1 - Real.log c) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hd hb)
      _ = Real.log (c / t) / (1 - Real.log c) := by
        rw [Real.log_div hc.ne' ht.ne']
        field_simp
        ring
      _ ≤ (4 * a * (1 - t / c)) / (1 - Real.log c) :=
        div_le_div_of_nonneg_right (logGap ht htc.le) hb.le
      _ ≤ _ := by
        rw [sub_div, div_self hs.ne']
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hratio 1) (by positivity)) hb.le
  have hdiv : (u t - u s) / (s - t) ≤ 4 * a / (s * (1 - Real.log c)) := by
    apply (div_le_iff₀ (sub_pos.mpr hts)).2
    refine hdiff.trans_eq ?_
    field_simp [hs.ne', hb.ne']
  have ha2 : a ^ 2 = √c / √t := by
    dsimp [a]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_div hc.le]
  calc
    (u s - u t) ^ 2 / (s - t) ^ 2 = ((u t - u s) / (s - t)) ^ 2 := by
      rw [div_pow]
      ring
    _ ≤ (4 * a / (s * (1 - Real.log c))) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg huv (sub_pos.mpr hts).le) hdiv 2
    _ = coefficient s * (√t)⁻¹ := by
      rw [div_pow, mul_pow, ha2, coefficient]
      change 4 ^ 2 * (√c / √t) / (s * (1 - Real.log c)) ^ 2 =
        16 * √c / (s ^ 2 * (1 - Real.log c) ^ 2) * (√t)⁻¹
      have hst := Real.sqrt_pos.2 ht
      field_simp
      ring

private theorem sqrt_inv_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (√t)⁻¹) (Ioo 0 c) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hc (s := -(1 / 2 : ℝ))).2 (by norm_num)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
  change t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹
  rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]

private theorem sqrt_inv_lintegral {c : ℝ} (hc : 0 < c) :
    (∫⁻ t in Ioo (0 : ℝ) c, ENNReal.ofReal ((√t)⁻¹) ∂volume) =
      ENNReal.ofReal (2 * √c) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (sqrt_inv_integrable hc)
    (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))]
  congr 1
  have heq : (∫ t in Ioo (0 : ℝ) c, (√t)⁻¹) =
      ∫ t in Ioo (0 : ℝ) c, t ^ (-(1 / 2 : ℝ)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (a := 0) (b := c) (Or.inl (by norm_num))]
  norm_num [Real.sqrt_eq_rpow, Real.zero_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  ring

private noncomputable def weight (s : ℝ) : ℝ :=
  min s 1 / (s ^ 2 * (1 - Real.log (min s 1)) ^ 2)

private theorem weight_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ weight s := by
  unfold weight
  exact div_nonneg (le_min hs.le zero_le_one) (by positivity)

private theorem logDenom_tendsto :
    Tendsto (fun t : ℝ => 1 - Real.log t) (𝓝[>] 0) atTop := by
  have hn : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (1 : ℝ) hn

private noncomputable def primitive (s : ℝ) : ℝ :=
  if s = 0 then 0 else (1 - Real.log s)⁻¹

private theorem primitive_cont : ContinuousOn primitive (Icc 0 1) := by
  intro s hs
  have hs' : 0 ≤ s := hs.1
  rcases hs'.eq_or_lt with h | h
  · subst s
    have hset : Icc (0 : ℝ) 1 = insert 0 (Ioc 0 1) := by
      ext t
      simp only [mem_Icc, mem_insert_iff, mem_Ioc]
      constructor <;> intro ht
      · rcases ht.1.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, ht.2⟩
      · rcases ht with rfl | ht
        · norm_num
        · exact ⟨ht.1.le, ht.2⟩
    rw [hset, continuousWithinAt_insert_self, ContinuousWithinAt,
      nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    have hlimit := tendsto_inv_atTop_zero.comp logDenom_tendsto
    simp only [primitive, if_true]
    refine hlimit.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    exact (if_neg (ne_of_gt hx)).symm
  · have hlog : Real.log s ≤ 0 := Real.log_nonpos h.le hs.2
    have hd : 1 - Real.log s ≠ 0 := by linarith
    apply ContinuousAt.continuousWithinAt
    have hcont := (continuousAt_const.sub (Real.continuousAt_log h.ne')).inv₀ hd
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact (if_neg (ne_of_gt hx)).symm

/-- The integrated bound has an integrable logarithmic singularity at zero. -/
private theorem weight_integrable : Integrable weight timeMeasure := by
  change IntegrableOn weight (Ioi (0 : ℝ))
  rw [← Ioo_union_Ici_eq_Ioi (show (0 : ℝ) < 1 by norm_num), integrableOn_union]
  constructor
  · have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt primitive (1 / (x * (1 - Real.log x) ^ 2)) x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx.2.le
      have hdenom : 1 - Real.log x ≠ 0 := by linarith
      have hder := ((Real.hasDerivAt_log hx0.ne').const_sub 1).inv hdenom
      have hder' : HasDerivAt (fun y => (1 - Real.log y)⁻¹)
          (1 / (x * (1 - Real.log x) ^ 2)) x := by
        have hval : -(-x⁻¹) / (1 - Real.log x) ^ 2 = 1 / (x * (1 - Real.log x) ^ 2) := by
          simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
        exact hval ▸ hder
      refine hder'.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      simp [primitive, ne_of_gt (show 0 < y from hy)]
    have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 / (x * (1 - Real.log x) ^ 2) :=
      fun x hx => div_nonneg zero_le_one (mul_nonneg hx.1.le (sq_nonneg _))
    have hi := (intervalIntegral.integrableOn_deriv_of_nonneg primitive_cont hd hpos).mono_set
      Ioo_subset_Ioc_self
    refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioo
    rw [weight, min_eq_left hx.2.le]
    have hx0 : 0 < x := hx.1
    have hlog := Real.log_nonpos hx0.le hx.2.le
    have hdenom : 1 - Real.log x ≠ 0 := by linarith
    field_simp
  · have hi := (integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one)
    refine hi.congr_fun (fun x hx => ?_) measurableSet_Ici
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    change x ^ (-(2 : ℝ)) = weight x
    rw [weight, min_eq_right hx, Real.log_one, sub_zero, one_pow, mul_one,
      Real.rpow_neg hx0, Real.rpow_two, one_div]

private noncomputable def lower (s t : ℝ) : ℝ≥0∞ :=
  if t < s then kernel s t else 0

private theorem kernel_meas : Measurable (fun p : ℝ × ℝ => kernel p.1 p.2) := by
  unfold kernel
  exact (((u_meas.comp measurable_fst).sub (u_meas.comp measurable_snd)).pow_const 2 |>.div
    ((measurable_fst.sub measurable_snd).pow_const 2)).ennreal_ofReal

private theorem lower_meas : Measurable (fun p : ℝ × ℝ => lower p.1 p.2) := by
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    kernel_meas measurable_const

/-- Integrate the kernel where the second time is less than the first. -/
private theorem lower_integral_bound {s : ℝ} (hs : 0 < s) :
    (∫⁻ t, lower s t ∂timeMeasure) ≤ ENNReal.ofReal (32 * weight s) := by
  let c := min s 1
  have hc : 0 < c := lt_min hs zero_lt_one
  have hcs : c ≤ s := min_le_left _ _
  have hb : (∫⁻ t, lower s t ∂timeMeasure) ≤
      ∫⁻ t, (Ioo (0 : ℝ) c).indicator
        (fun t => ENNReal.ofReal (coefficient s * (√t)⁻¹)) t ∂timeMeasure := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))]
      with t ht
    have ht0 : 0 < t := ht
    by_cases htc : t < c
    · rw [lower, if_pos (htc.trans_le hcs), indicator_of_mem (show t ∈ Ioo 0 c from ⟨ht0, htc⟩), kernel]
      exact ENNReal.ofReal_le_ofReal (kernel_bound ht0 htc)
    · rw [indicator_of_notMem (fun h : t ∈ Ioo 0 c => htc h.2), lower]
      split_ifs with hts
      · have h1 : 1 ≤ t := by
          by_contra! ht1
          exact htc (lt_min hts ht1)
        simp [kernel, u_eq_zero h1, u_eq_zero (h1.trans hts.le)]
      · rfl
  calc
    (∫⁻ t, lower s t ∂timeMeasure) ≤ _ := hb
    _ = ∫⁻ t in Ioo 0 c, ENNReal.ofReal (coefficient s * (√t)⁻¹) ∂volume := by
      rw [lintegral_indicator measurableSet_Ioo, timeMeasure,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (fun _ hx => hx.1)]
    _ = ENNReal.ofReal (coefficient s) * ENNReal.ofReal (2 * √c) := by
      simp_rw [ENNReal.ofReal_mul (coefficient_nonneg s)]
      rw [lintegral_const_mul, sqrt_inv_lintegral hc]
      fun_prop
    _ = ENNReal.ofReal (32 * weight s) := by
      rw [← ENNReal.ofReal_mul (coefficient_nonneg s)]
      congr 1
      unfold coefficient weight
      change 16 * √c / (s ^ 2 * (1 - Real.log c) ^ 2) * (2 * √c) =
        32 * (c / (s ^ 2 * (1 - Real.log c) ^ 2))
      rw [div_mul_eq_mul_div]
      ring_nf
      rw [Real.sq_sqrt hc.le]
      ring

private theorem triangular_finite :
    (∫⁻ s, ∫⁻ t, lower s t ∂timeMeasure ∂timeMeasure) < ⊤ := by
  have hw : Integrable (fun s => 32 * weight s) timeMeasure :=
    weight_integrable.const_mul 32
  have hn : 0 ≤ᵐ[timeMeasure] (fun s => 32 * weight s) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))]
      with s hs
    exact mul_nonneg (by norm_num) (weight_nonneg hs)
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr
    ((lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable hn).2 hw))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))]
    with s hs using lower_integral_bound hs

private theorem kernel_symm (s t : ℝ) : kernel t s = kernel s t := by
  unfold kernel
  rw [show (u t - u s) ^ 2 = (u s - u t) ^ 2 by ring,
    show (t - s) ^ 2 = (s - t) ^ 2 by ring]

private theorem kernel_split (s t : ℝ) : kernel s t = lower s t + lower t s := by
  rcases lt_trichotomy t s with h | rfl | h
  · simp [lower, h, not_lt_of_gt h]
  · simp [lower, kernel]
  · simp [lower, h, not_lt_of_gt h, kernel_symm s t]

private theorem kernel_finite :
    (∫⁻ s, ∫⁻ t, kernel s t ∂timeMeasure ∂timeMeasure) < ⊤ := by
  have hm (s : ℝ) : Measurable (lower s) :=
    lower_meas.comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (fun s => ∫⁻ t, lower s t ∂timeMeasure) :=
    lower_meas.lintegral_prod_right
  have hsum (s : ℝ) : (∫⁻ t, kernel s t ∂timeMeasure) =
      (∫⁻ t, lower s t ∂timeMeasure) + (∫⁻ t, lower t s ∂timeMeasure) :=
    (lintegral_congr (kernel_split s)).trans (lintegral_add_left (hm s) _)
  have hswap :
      (∫⁻ s, ∫⁻ t, lower t s ∂timeMeasure ∂timeMeasure) =
      ∫⁻ s, ∫⁻ t, lower s t ∂timeMeasure ∂timeMeasure :=
    lintegral_lintegral_swap (f := fun s t => lower t s)
      (lower_meas.comp measurable_swap).aemeasurable
  simp_rw [hsum]
  rw [lintegral_add_left hm', hswap]
  exact ENNReal.add_lt_top.mpr ⟨triangular_finite, triangular_finite⟩

private theorem u_sq_integrable : Integrable (fun t => u t ^ 2) timeMeasure := by
  change IntegrableOn (fun t => u t ^ 2) (Ioi (0 : ℝ))
  rw [← Ioo_union_Ici_eq_Ioi (show (0 : ℝ) < 1 by norm_num), integrableOn_union]
  constructor
  · apply ((sqrt_inv_integrable zero_lt_one).const_mul (16 : ℝ)).mono'
      (u_meas.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h := kernel_bound (s := 1) ht0 (by simpa using ht1)
    simp [coefficient, u_eq_zero le_rfl] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 < (1 - t) ^ 2 := by positivity
    have h2 : (1 - t) ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)]
    exact ((div_le_iff₀ h1).1 h).trans
      (mul_le_of_le_one_right (by positivity) h2)
  · refine (integrable_zero ℝ ℝ (volume.restrict (Ici (1 : ℝ)))).congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ici (a := (1 : ℝ)))] with t ht
    simp [u_eq_zero ht]

private def origin : Horizontal 0 := fun i => i.elim0

private theorem horizontal_volume : (volume : Measure (Horizontal 0)) = Measure.dirac origin :=
  Measure.volume_pi_eq_dirac origin

private theorem lift_sq_integrable :
    Integrable (fun p : Point 0 => u p.2 ^ 2) (halfMeasure 0) := by
  have hm : Measurable (fun p : Point 0 => u p.2 ^ 2) :=
    (u_meas.comp measurable_snd).pow_const 2
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).1 ?_
  rw [halfMeasure, lintegral_prod _ hm.ennreal_ofReal.aemeasurable, horizontal_volume,
    lintegral_dirac]
  exact (lintegral_ofReal_ne_top_iff_integrable (u_meas.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).2 u_sq_integrable

private theorem lift_energy_finite : verticalEnergy (fun p : Point 0 => u p.2) < ⊤ := by
  unfold verticalEnergy
  simp only [horizontal_volume, lintegral_const, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  exact kernel_finite

private theorem u_tendsto : Tendsto u (𝓝[>] 0) atTop := by
  refine (Real.tendsto_log_atTop.comp logDenom_tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  simp [u, min_eq_left hx.2.le]

private theorem no_trace (b : Horizontal 0 → ℝ) :
    ¬ HasTrace (fun p : Point 0 => u p.2) b := by
  classical
  intro hb
  obtain ⟨δ, hδ, hbδ⟩ := hb {origin} isCompact_singleton 1 zero_lt_one
  simp only [horizontal_volume, restrict_dirac' (measurableSet_singleton origin),
    if_pos (mem_singleton origin), lintegral_dirac] at hbδ
  have hu := u_tendsto.eventually_ge_atTop (b origin + 1)
  obtain ⟨a, ha, hau⟩ := (mem_nhdsGT_iff_exists_Ioo_subset'
    (u' := 1) (show (0 : ℝ) < 1 by norm_num)).1 hu
  let r := min a δ
  have hr : 0 < r := lt_min ha hδ
  have hm : (volume.restrict (Ioo 0 r) : Measure ℝ) ≠ 0 := by
    intro hz
    have hz' := congrArg (fun μ : Measure ℝ => μ univ) hz
    simp [Real.volume_Ioo, hr.not_ge, ENNReal.ofReal_eq_zero] at hz'
  let : (ae (volume.restrict (Ioo 0 r) : Measure ℝ)).NeBot := ae_neBot.2 hm
  have hsub : Ioo 0 r ⊆ Ioo 0 δ := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hb' := ae_mono (Measure.restrict_mono hsub le_rfl) hbδ
  have hfalse : ∀ᵐ _ ∂(volume.restrict (Ioo 0 r) : Measure ℝ), False := by
    filter_upwards [hb', ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht ht'
    have hut : b origin + 1 ≤ u t := hau ⟨ht'.1, ht'.2.trans_le (min_le_left _ _)⟩
    have hsq : 1 ≤ (u t - b origin) ^ 2 := by nlinarith
    have hle := ENNReal.ofReal_le_ofReal hsq
    exact (not_lt_of_ge (by simpa using hle)) ht
  exact hfalse.exists.elim (fun _ h => h)

end OMA.P_mo_156542

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156542.main) := by
  open OMA.P_mo_156542 in
  intro h
  obtain ⟨_, b, _, _, _, hb, _⟩ :=
    h 0 (fun p => u p.2) (u_meas.comp measurable_snd) lift_sq_integrable lift_energy_finite
  exact no_trace b hb
