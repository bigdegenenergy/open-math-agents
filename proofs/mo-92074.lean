import OMAStatements.S_mo_92074

open OMA.S_mo_92074
open Set MeasureTheory Filter Topology

namespace OMA.P_mo_92074

lemma exists_damping {a : ℝ → ℝ} (ha : LocalKernel a) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c ≥ 0, (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c)) ≤ 1 / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let F : ℕ → ℝ → ℝ := fun k s => ‖a s‖ * Real.exp (-s * (k : ℝ))
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k =>
    (ha T hT).norm.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * (k : ℝ))).aestronglyMeasurable
  have hbound_int : Integrable (fun s => ‖a s‖) μ := (ha T hT).norm
  have h_bound : ∀ k, ∀ᵐ s ∂μ, ‖F k s‖ ≤ ‖a s‖ := fun k => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hexp_pos : 0 ≤ Real.exp (-s * (k : ℝ)) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-s * (k : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hs0 : 0 ≤ s := hs.1.le
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hexp_pos)]
    exact mul_le_of_le_one_right (norm_nonneg _) hexp_le
  have h_lim : ∀ᵐ s ∂μ, Tendsto (fun k => F k s) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1 : Tendsto (fun k : ℕ => -s * (k : ℝ)) atTop atBot := by
      have hns : -s < 0 := neg_lt_zero.mpr hs.1
      exact Tendsto.const_mul_atTop_of_neg hns tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => Real.exp (-s * (k : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [F] using h2.const_mul ‖a s‖
  have htend : Tendsto (fun k : ℕ => ∫ s, F k s ∂μ) atTop (𝓝 (∫ _s, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun s => ‖a s‖) hF_meas hbound_int h_bound h_lim
  rw [integral_zero] at htend
  have hev : ∀ᶠ k : ℕ in atTop, ∫ s, F k s ∂μ < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases hev.exists with ⟨k, hk⟩
  exact ⟨(k : ℝ), Nat.cast_nonneg k, hk.le⟩

lemma integrableOn_mul_continuous {a f : ℝ → ℝ} (ha : LocalKernel a)
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => a s * f (t - s)) (Ioc 0 t) := by
  have hfc : ContinuousOn f (Icc 0 t) := hf.mono (fun _ hx => hx.1)
  rcases isCompact_Icc.exists_bound_of_continuousOn hfc with ⟨M, hM⟩
  have hmeas_f : AEStronglyMeasurable (fun s => f (t - s)) (volume.restrict (Ioc 0 t)) := by
    have hcont : ContinuousOn (fun s => f (t - s)) (Ioc 0 t) :=
      hf.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => by simp only [mem_Ici]; linarith [hs.2])
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hmeas : AEStronglyMeasurable (fun s => a s * f (t - s)) (volume.restrict (Ioc 0 t)) :=
    (ha t ht).aestronglyMeasurable.mul hmeas_f
  refine ((ha t ht).norm.mul_const M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (norm_nonneg _)

lemma continuousOn_causal {a f : ℝ → ℝ} (ha : LocalKernel a) (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (causal a f) (Ici 0) := by
  intro t₀ ht₀
  let T : ℝ := t₀ + 1
  have hT : 0 ≤ T := by linarith [mem_Ici.mp ht₀]
  have hfc : ContinuousOn f (Icc 0 T) := hf.mono (fun _ hx => hx.1)
  rcases isCompact_Icc.exists_bound_of_continuousOn hfc with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT⟩)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let F : ℝ → ℝ → ℝ := fun t s => (Ioc 0 t).indicator (fun s => a s * f (t - s)) s
  have hF_eq : ∀ t ∈ Icc 0 T, causal a f t = ∫ s, F t s ∂μ := by
    intro t ht
    rw [causal]
    symm
    change ∫ s in Ioc 0 T, (Ioc 0 t).indicator (fun s => a s * f (t - s)) s = _
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2)]
  have hcw : ContinuousWithinAt (fun t => ∫ s, F t s ∂μ) (Icc 0 T) t₀ := by
    refine continuousWithinAt_of_dominated (bound := fun s => ‖a s‖ * M) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hcont_f : ContinuousOn (fun s => f (t - s)) (Ioc 0 t) :=
        hf.comp (continuous_const.sub continuous_id).continuousOn
          (fun s hs => by simp only [mem_Ici]; linarith [hs.2])
      have hmeas_af : AEStronglyMeasurable (fun s => a s * f (t - s)) (volume.restrict (Ioc 0 t)) :=
        (ha t ht.1).aestronglyMeasurable.mul (hcont_f.aestronglyMeasurable measurableSet_Ioc)
      have hmeas_ind : AEStronglyMeasurable (F t) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hmeas_af
      exact hmeas_ind.mono_measure Measure.restrict_le_self
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _hs
      by_cases hst : s ∈ Ioc 0 t
      · simp only [F, indicator_of_mem hst, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (hM (t - s) ⟨by linarith [hst.2], by linarith [hst.1, ht.2]⟩) (norm_nonneg _)
      · simp only [F, indicator_of_notMem hst, norm_zero]
        exact mul_nonneg (norm_nonneg _) hM0
    · exact (ha T hT).norm.mul_const M
    · have hne : ∀ᵐ s ∂μ, s ≠ t₀ := by
        rw [ae_iff]
        have hle : μ {s | ¬s ≠ t₀} ≤ volume {t₀} := by
          simpa using Measure.restrict_apply_le (Ioc 0 T) {t₀}
        exact le_antisymm (hle.trans (by simp)) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hst₀
      rcases lt_or_gt_of_ne hst₀ with hslt | hsgt
      · have hnhds : Ioi s ∈ 𝓝[Icc 0 T] t₀ :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hslt)
        have hcont_at : ContinuousWithinAt (fun t => a s * f (t - s)) (Icc 0 T) t₀ := by
          refine continuousWithinAt_const.mul ?_
          have hsub_cont : ContinuousWithinAt (fun t => t - s) (Icc 0 T) t₀ :=
            (continuous_id.sub continuous_const).continuousWithinAt
          have hmaps : MapsTo (fun t => t - s) (Icc 0 T ∩ Ioi s) (Ici 0) :=
            fun t ht => by simp only [mem_Ici]; linarith [mem_Ioi.mp ht.2]
          have hcw_inter : ContinuousWithinAt (fun t => f (t - s)) (Icc 0 T ∩ Ioi s) t₀ :=
            (hf (t₀ - s) (by simp only [mem_Ici]; linarith)).comp (f := fun t => t - s)
              (hsub_cont.mono inter_subset_left) hmaps
          exact hcw_inter.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhds)
        refine hcont_at.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hnhds] with t ht
          have hmem : s ∈ Ioc 0 t := ⟨hs.1, le_of_lt ht⟩
          simp [F, indicator_of_mem hmem]
        · have hmem : s ∈ Ioc 0 t₀ := ⟨hs.1, le_of_lt hslt⟩
          simp [F, indicator_of_mem hmem]
      · have hnhds : Iio s ∈ 𝓝[Icc 0 T] t₀ :=
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsgt)
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hnhds] with t ht
          have hnmem : s ∉ Ioc 0 t := fun h => not_lt_of_ge h.2 ht
          simp [F, indicator_of_notMem hnmem]
        · have hnmem : s ∉ Ioc 0 t₀ := fun h => not_lt_of_ge h.2 hsgt
          simp [F, indicator_of_notMem hnmem]
  have hcw' : ContinuousWithinAt (causal a f) (Icc 0 T) t₀ :=
    hcw.congr hF_eq (hF_eq t₀ ⟨ht₀, by linarith⟩)
  have hmem_nhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := by
    have hlt : t₀ < T := by linarith
    have hIio : Iio T ∈ 𝓝[Ici 0] t₀ := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin, hIio] with t ht1 ht2
    exact ⟨ht1, ht2.le⟩
  exact hcw'.mono_of_mem_nhdsWithin hmem_nhds

lemma continuousOn_coeff {a : ℝ → ℝ} (ha : LocalKernel a) :
    ∀ n : ℕ, ContinuousOn (coeff a n) (Ici 0)
  | 0 => continuousOn_const
  | n + 1 => (continuousOn_causal ha (continuousOn_coeff ha n)).neg

lemma norm_coeff_le {a : ℝ → ℝ} (ha : LocalKernel a) {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hI : (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c)) ≤ 1 / 2) :
    ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T → ‖coeff a n t‖ ≤ (1 / 2 : ℝ) ^ n * Real.exp (t * c) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simp only [coeff, norm_one, pow_zero, one_mul, Real.one_le_exp_iff]
    exact mul_nonneg ht.1 hc
  | succ n ih =>
    intro t ht
    have h_int_exp : IntegrableOn (fun s => ‖a s‖ * Real.exp (-s * c)) (Ioc 0 T) := by
      refine (ha T hT).norm.mono' ?_ ?_
      · exact (ha T hT).norm.aestronglyMeasurable.mul
          (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * c)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [Real.exp_le_one_iff]
        nlinarith [hs.1]
    have h_int_lhs : IntegrableOn (fun s => ‖a s * coeff a n (t - s)‖) (Ioc 0 t) :=
      (integrableOn_mul_continuous ha (continuousOn_coeff ha n) ht.1).norm
    have h_int_rhs : IntegrableOn
        (fun s => ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * (‖a s‖ * Real.exp (-s * c))) (Ioc 0 t) :=
      (h_int_exp.mono_set (Ioc_subset_Ioc_right ht.2)).const_mul _
    calc
      ‖coeff a (n + 1) t‖ = ‖∫ s in Ioc 0 t, a s * coeff a n (t - s)‖ := by
        simp [coeff, causal]
      _ ≤ ∫ s in Ioc 0 t, ‖a s * coeff a n (t - s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * (‖a s‖ * Real.exp (-s * c)) := by
        refine setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioc ?_
        intro s hs
        rw [norm_mul]
        have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        have hih := ih (t - s) hts
        have hexp : Real.exp ((t - s) * c) = Real.exp (t * c) * Real.exp (-s * c) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp] at hih
        calc
          ‖a s‖ * ‖coeff a n (t - s)‖
              ≤ ‖a s‖ * ((1 / 2 : ℝ) ^ n * (Real.exp (t * c) * Real.exp (-s * c))) :=
            mul_le_mul_of_nonneg_left hih (norm_nonneg _)
          _ = ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * (‖a s‖ * Real.exp (-s * c)) := by ring
      _ = ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * ∫ s in Ioc 0 t, ‖a s‖ * Real.exp (-s * c) :=
        integral_const_mul _ _
      _ ≤ ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * ∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (Real.exp_pos _).le)
        refine setIntegral_mono_set h_int_exp ?_ (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
        exact Eventually.of_forall fun s => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (1 / 2 : ℝ) ^ (n + 1) * Real.exp (t * c) := by ring

lemma tail_bound_of_damping {a : ℝ → ℝ} (ha : LocalKernel a) {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hI : (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c)) ≤ 1 / 2) :
    ∀ (N : ℕ) (t : ℝ), t ∈ Icc 0 T →
      ‖kernelSum a t - ∑ n ∈ Finset.range N, coeff a n t‖ ≤
        2 * (1 / 2 : ℝ) ^ N * Real.exp (T * c) := by
  intro N t ht
  have hbd : ∀ n : ℕ, ‖coeff a n t‖ ≤ (1 / 2 : ℝ) ^ n * Real.exp (T * c) := fun n =>
    (norm_coeff_le ha hT hc hI n t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hc))
        (by positivity))
  have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * Real.exp (T * c)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum : Summable (fun n : ℕ => coeff a n t) :=
    Summable.of_norm_bounded hsum_geom hbd
  have hsplit : kernelSum a t - ∑ n ∈ Finset.range N, coeff a n t = ∑' n, coeff a (n + N) t := by
    rw [kernelSum, ← hsum.sum_add_tsum_nat_add N]
    ring
  rw [hsplit]
  have hsum_tail_norm : Summable (fun n : ℕ => ‖coeff a (n + N) t‖) :=
    (hsum.norm).comp_injective (add_left_injective N)
  have hsum_tail_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N) * Real.exp (T * c)) :=
    hsum_geom.comp_injective (add_left_injective N)
  calc
    ‖∑' n, coeff a (n + N) t‖ ≤ ∑' n, ‖coeff a (n + N) t‖ :=
      norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' n, (1 / 2 : ℝ) ^ (n + N) * Real.exp (T * c) :=
      hsum_tail_norm.tsum_le_tsum (fun n => hbd (n + N)) hsum_tail_geom
    _ = (1 / 2 : ℝ) ^ N * Real.exp (T * c) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N) * Real.exp (T * c)) =
          fun n : ℕ => ((1 / 2 : ℝ) ^ N * Real.exp (T * c)) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_add]; ring
      rw [this, tsum_mul_left]
    _ = 2 * (1 / 2 : ℝ) ^ N * Real.exp (T * c) := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

lemma continuousOn_kernelSum {a : ℝ → ℝ} (ha : LocalKernel a) :
    ContinuousOn (kernelSum a) (Ici 0) := by
  intro t₀ ht₀
  let T : ℝ := t₀ + 1
  have hT : 0 ≤ T := by linarith [mem_Ici.mp ht₀]
  rcases exists_damping ha hT with ⟨c, hc, hI⟩
  have hcont_Icc : ContinuousOn (kernelSum a) (Icc 0 T) := by
    have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * Real.exp (T * c)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    refine continuousOn_tsum (fun n => (continuousOn_coeff ha n).mono (fun _ hx => hx.1))
      hsum_geom ?_
    intro n t ht
    exact (norm_coeff_le ha hT hc hI n t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hc))
        (by positivity))
  have hcw : ContinuousWithinAt (kernelSum a) (Icc 0 T) t₀ := hcont_Icc t₀ ⟨ht₀, by linarith⟩
  have hmem_nhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := by
    have hlt : t₀ < T := by linarith
    have hIio : Iio T ∈ 𝓝[Ici 0] t₀ := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin, hIio] with t ht1 ht2
    exact ⟨ht1, ht2.le⟩
  exact hcw.mono_of_mem_nhdsWithin hmem_nhds

lemma intervalIntegral_conv_eq_causal (a f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, a (t - s) * f s) = causal a f t := by
  have h := intervalIntegral.integral_comp_sub_left (fun s => a s * f (t - s)) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [h, intervalIntegral.integral_of_le ht, causal]

lemma solves_kernelSum {a : ℝ → ℝ} (ha : LocalKernel a) : Solves a (kernelSum a) := by
  refine ⟨continuousOn_kernelSum ha, fun t ht => ?_⟩
  rw [intervalIntegral_conv_eq_causal a (kernelSum a) ht]
  rcases exists_damping ha ht with ⟨c, hc, hI⟩
  have hbd : ∀ n : ℕ, ∀ u ∈ Icc 0 t, ‖coeff a n u‖ ≤ (1 / 2 : ℝ) ^ n * Real.exp (t * c) :=
    fun n u hu => (norm_coeff_le ha ht hc hI n u hu).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 hc))
        (by positivity))
  have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * Real.exp (t * c)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum_t : Summable (fun n : ℕ => coeff a n t) :=
    Summable.of_norm_bounded hsum_geom (fun n => hbd n t ⟨ht, le_rfl⟩)
  have hstep : kernelSum a t = 1 - ∑' n, causal a (coeff a n) t := by
    rw [kernelSum, hsum_t.tsum_eq_zero_add]
    simp only [coeff, tsum_neg]
    ring
  rw [hstep]
  congr 1
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let F : ℕ → ℝ → ℝ := fun n s => a s * coeff a n (t - s)
  have hF_int : ∀ n, Integrable (F n) μ := fun n =>
    integrableOn_mul_continuous ha (continuousOn_coeff ha n) ht
  have hF_sum : Summable (fun n => ∫ s, ‖F n s‖ ∂μ) := by
    have hM_sum : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * ∫ s, ‖a s‖ ∂μ) :=
      hsum_geom.mul_right _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _) (fun n => ?_) hM_sum
    have h_int_rhs : Integrable (fun s => ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * ‖a s‖) μ :=
      (ha t ht).norm.const_mul _
    calc
      ∫ s, ‖F n s‖ ∂μ ≤ ∫ s, ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * ‖a s‖ ∂μ := by
        refine setIntegral_mono_on (hF_int n).norm h_int_rhs measurableSet_Ioc ?_
        intro s hs
        rw [norm_mul, mul_comm ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) ‖a s‖]
        exact mul_le_mul_of_nonneg_left
          (hbd n (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (norm_nonneg _)
      _ = ((1 / 2 : ℝ) ^ n * Real.exp (t * c)) * ∫ s, ‖a s‖ ∂μ := integral_const_mul _ _
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  change ∑' n, ∫ s, F n s ∂μ = causal a (kernelSum a) t
  rw [hhas.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro s _hs
  simp only [F, kernelSum, tsum_mul_left]

lemma eqOn_kernelSum_of_solves {a x : ℝ → ℝ} (ha : LocalKernel a) (hx : Solves a x) :
    EqOn x (kernelSum a) (Ici 0) := by
  intro t ht
  rcases exists_damping ha ht with ⟨c, hc, hI⟩
  let d : ℝ → ℝ := fun u => x u - kernelSum a u
  have hd_cont : ContinuousOn d (Icc 0 t) :=
    (hx.1.sub (continuousOn_kernelSum ha)).mono (fun _ h => h.1)
  rcases isCompact_Icc.exists_bound_of_continuousOn hd_cont with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, ht⟩)
  have hd_eq : ∀ u ∈ Icc 0 t, d u = -causal a d u := by
    intro u hu
    have h1 := hx.2 u hu.1
    have h2 := (solves_kernelSum ha).2 u hu.1
    rw [intervalIntegral_conv_eq_causal a x hu.1] at h1
    rw [intervalIntegral_conv_eq_causal a (kernelSum a) hu.1] at h2
    have hint1 := integrableOn_mul_continuous ha hx.1 hu.1
    have hint2 := integrableOn_mul_continuous ha (continuousOn_kernelSum ha) hu.1
    have hsub : causal a d u = causal a x u - causal a (kernelSum a) u := by
      simp only [causal, d, mul_sub]
      exact integral_sub hint1 hint2
    linarith
  have hd_bound : ∀ n : ℕ, ∀ u ∈ Icc 0 t, ‖d u‖ ≤ M * (1 / 2 : ℝ) ^ n * Real.exp (u * c) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, mul_one]
      exact (hM u hu).trans (le_mul_of_one_le_right hM0 (Real.one_le_exp (mul_nonneg hu.1 hc)))
    | succ n ih =>
      intro u hu
      have h_int_exp : IntegrableOn (fun s => ‖a s‖ * Real.exp (-s * c)) (Ioc 0 t) := by
        refine (ha t ht).norm.mono' ?_ ?_
        · exact (ha t ht).norm.aestronglyMeasurable.mul
            (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * c)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          rw [Real.exp_le_one_iff]
          nlinarith [hs.1]
      have h_int_lhs : IntegrableOn (fun s => ‖a s * d (u - s)‖) (Ioc 0 u) :=
        (integrableOn_mul_continuous ha (hx.1.sub (continuousOn_kernelSum ha)) hu.1).norm
      have h_int_rhs : IntegrableOn
          (fun s => (M * (1 / 2 : ℝ) ^ n * Real.exp (u * c)) * (‖a s‖ * Real.exp (-s * c)))
          (Ioc 0 u) :=
        (h_int_exp.mono_set (Ioc_subset_Ioc_right hu.2)).const_mul _
      calc
        ‖d u‖ = ‖∫ s in Ioc 0 u, a s * d (u - s)‖ := by rw [hd_eq u hu, norm_neg, causal]
        _ ≤ ∫ s in Ioc 0 u, ‖a s * d (u - s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 u,
              (M * (1 / 2 : ℝ) ^ n * Real.exp (u * c)) * (‖a s‖ * Real.exp (-s * c)) := by
          refine setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioc ?_
          intro s hs
          rw [norm_mul]
          have hus : u - s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
          have hih := ih (u - s) hus
          have hexp : Real.exp ((u - s) * c) = Real.exp (u * c) * Real.exp (-s * c) := by
            rw [← Real.exp_add]; ring_nf
          rw [hexp] at hih
          calc
            ‖a s‖ * ‖d (u - s)‖
                ≤ ‖a s‖ * (M * (1 / 2 : ℝ) ^ n * (Real.exp (u * c) * Real.exp (-s * c))) :=
              mul_le_mul_of_nonneg_left hih (norm_nonneg _)
            _ = (M * (1 / 2 : ℝ) ^ n * Real.exp (u * c)) * (‖a s‖ * Real.exp (-s * c)) := by ring
        _ = (M * (1 / 2 : ℝ) ^ n * Real.exp (u * c)) * ∫ s in Ioc 0 u, ‖a s‖ * Real.exp (-s * c) :=
          integral_const_mul _ _
        _ ≤ (M * (1 / 2 : ℝ) ^ n * Real.exp (u * c)) * ∫ s in Ioc 0 t, ‖a s‖ * Real.exp (-s * c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_set h_int_exp ?_ (Eventually.of_forall (Ioc_subset_Ioc_right hu.2))
          exact Eventually.of_forall fun s => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ (M * (1 / 2 : ℝ) ^ n * Real.exp (u * c)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
        _ = M * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (u * c) := by ring
  have htend : Tendsto (fun n : ℕ => M * (1 / 2 : ℝ) ^ n * Real.exp (t * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h1.const_mul M).mul_const (Real.exp (t * c))
  have hzero : ‖d t‖ ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun n => hd_bound n t ⟨ht, le_rfl⟩)
  have hdt : d t = 0 := norm_le_zero_iff.mp hzero
  exact sub_eq_zero.mp hdt

lemma convexOn_Ici_of_midpoint {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hmid : ∀ u ≥ 0, ∀ v ≥ 0, g ((u + v) / 2) ≤ (g u + g v) / 2) :
    ConvexOn ℝ (Ici 0) g := by
  have hdyadic : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n →
      ∀ u ≥ 0, ∀ v ≥ 0,
        g ((1 - (k : ℝ) / (2 : ℝ) ^ n) * u + ((k : ℝ) / (2 : ℝ) ^ n) * v) ≤
          (1 - (k : ℝ) / (2 : ℝ) ^ n) * g u + ((k : ℝ) / (2 : ℝ) ^ n) * g v := by
    intro n
    induction n with
    | zero =>
      intro k hk u _ v _
      interval_cases k
      · simp
      · simp
    | succ n ih =>
      intro k hk u hu v hv
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : m ≤ 2 ^ n := by omega
        have hEq : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; ring
        rw [hEq]
        exact ih m hm u hu v hv
      · have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        set θ1 : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        set θ2 : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        set θ : ℝ := ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
        have hθ : θ = (θ1 + θ2) / 2 := by
          simp only [θ, θ1, θ2]; push_cast; rw [pow_succ]; ring
        have hθ1_le : θ1 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hm1
        have hθ2_le : θ2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hm2
        have hθ1_nn : 0 ≤ θ1 := by positivity
        have hθ2_nn : 0 ≤ θ2 := by positivity
        have hx1 : 0 ≤ (1 - θ1) * u + θ1 * v := by nlinarith
        have hx2 : 0 ≤ (1 - θ2) * u + θ2 * v := by nlinarith
        have harg : (1 - θ) * u + θ * v =
            (((1 - θ1) * u + θ1 * v) + ((1 - θ2) * u + θ2 * v)) / 2 := by
          rw [hθ]; ring
        rw [harg]
        calc
          g ((((1 - θ1) * u + θ1 * v) + ((1 - θ2) * u + θ2 * v)) / 2)
              ≤ (g ((1 - θ1) * u + θ1 * v) + g ((1 - θ2) * u + θ2 * v)) / 2 :=
            hmid _ hx1 _ hx2
          _ ≤ (((1 - θ1) * g u + θ1 * g v) + ((1 - θ2) * g u + θ2 * g v)) / 2 := by
            linarith [ih m hm1 u hu v hv, ih (m + 1) hm2 u hu v hv]
          _ = (1 - θ) * g u + θ * g v := by rw [hθ]; ring
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  simp only [smul_eq_mul, ha_eq]
  let k : ℕ → ℕ := fun n => Nat.floor (b * (2 : ℝ) ^ n)
  let θ : ℕ → ℝ := fun n => (k n : ℝ) / (2 : ℝ) ^ n
  have hk_le : ∀ n, k n ≤ 2 ^ n := fun n => by
    have h1 : b * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    exact Nat.floor_le_of_le h1
  have hθ_tend : Tendsto θ atTop (𝓝 b) := by
    have h_low : Tendsto (fun n : ℕ => b - (1 / 2 : ℝ) ^ n) atTop (𝓝 b) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_low tendsto_const_nhds ?_ ?_
    · intro n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : b * (2 : ℝ) ^ n - 1 < (k n : ℝ) := by
        linarith [Nat.lt_floor_add_one (b * (2 : ℝ) ^ n)]
      have hdiv : (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n ≤ θ n :=
        (div_le_div_iff_of_pos_right hpos).mpr hlt.le
      have heq : (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = b - (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow]; field_simp
      linarith
    · intro n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hle : (k n : ℝ) ≤ b * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      exact (div_le_iff₀ hpos).mpr hle
  have harg_mem : ∀ n, (1 - θ n) * u + θ n * v ∈ Ici 0 := fun n => by
    have hθ_nn : 0 ≤ θ n := by positivity
    have hθ_le : θ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hk_le n
    simp only [mem_Ici]
    nlinarith [mem_Ici.mp hu, mem_Ici.mp hv]
  have harg_tend : Tendsto (fun n => (1 - θ n) * u + θ n * v) atTop (𝓝 ((1 - b) * u + b * v)) :=
    ((tendsto_const_nhds.sub hθ_tend).mul_const u).add (hθ_tend.mul_const v)
  have harg_tend_within :
      Tendsto (fun n => (1 - θ n) * u + θ n * v) atTop (𝓝[Ici 0] ((1 - b) * u + b * v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_tend
      (Eventually.of_forall harg_mem)
  have hlhs : Tendsto (fun n => g ((1 - θ n) * u + θ n * v)) atTop
      (𝓝 (g ((1 - b) * u + b * v))) :=
    (hg ((1 - b) * u + b * v) (by simp only [mem_Ici]; nlinarith [mem_Ici.mp hu, mem_Ici.mp hv])).tendsto.comp
      harg_tend_within
  have hrhs : Tendsto (fun n => (1 - θ n) * g u + θ n * g v) atTop
      (𝓝 ((1 - b) * g u + b * g v)) :=
    ((tendsto_const_nhds.sub hθ_tend).mul_const (g u)).add (hθ_tend.mul_const (g v))
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun n => hdyadic n (k n) (hk_le n) u hu v hv)

lemma exists_solves_logConvex_iff_passes {a : ℝ → ℝ} (ha : LocalKernel a) :
    (∃ x, Solves a x ∧ LogConvex x) ↔ Passes a := by
  constructor
  · rintro ⟨x, hx, hlc⟩
    have heq := eqOn_kernelSum_of_solves ha hx
    refine ⟨fun t ht => ?_, fun u hu v hv => ?_⟩
    · rw [← heq ht]; exact hlc.1 t ht
    · have hpos_u : 0 < kernelSum a u := by rw [← heq hu]; exact hlc.1 u hu
      have hpos_v : 0 < kernelSum a v := by rw [← heq hv]; exact hlc.1 v hv
      have hpos_m : 0 < kernelSum a ((u + v) / 2) := by
        rw [← heq (by linarith : 0 ≤ (u + v) / 2)]; exact hlc.1 _ (by linarith)
      have hconv := hlc.2.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [Function.comp_apply, smul_eq_mul] at hconv
      have hmid_arg : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
      rw [hmid_arg, heq (by linarith : 0 ≤ (u + v) / 2), heq hu, heq hv] at hconv
      have hlog : 2 * Real.log (kernelSum a ((u + v) / 2)) ≤
          Real.log (kernelSum a u) + Real.log (kernelSum a v) := by linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_add, Real.exp_log hpos_u, Real.exp_log hpos_v] at hexp
      have hlhs : Real.exp (2 * Real.log (kernelSum a ((u + v) / 2))) =
          kernelSum a ((u + v) / 2) ^ 2 := by
        rw [show (2 : ℝ) * Real.log (kernelSum a ((u + v) / 2)) =
          Real.log (kernelSum a ((u + v) / 2)) + Real.log (kernelSum a ((u + v) / 2)) by ring,
          Real.exp_add, Real.exp_log hpos_m, sq]
      linarith
  · intro hp
    refine ⟨kernelSum a, solves_kernelSum ha, hp.1, ?_⟩
    have hcont_log : ContinuousOn (Real.log ∘ kernelSum a) (Ici 0) :=
      (continuousOn_kernelSum ha).log fun t ht => (hp.1 t ht).ne'
    refine convexOn_Ici_of_midpoint hcont_log fun u hu v hv => ?_
    simp only [Function.comp_apply]
    have hpos_u := hp.1 u hu
    have hpos_v := hp.1 v hv
    have hpos_m := hp.1 ((u + v) / 2) (by linarith)
    have hsq := hp.2 u hu v hv
    have hlog := Real.log_le_log (sq_pos_of_pos hpos_m) hsq
    rw [Real.log_pow, Real.log_mul hpos_u.ne' hpos_v.ne'] at hlog
    push_cast at hlog
    linarith

noncomputable def exA (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.exp (-2 * t) - (1 / 2 : ℝ) * Real.exp (-6 * t)

noncomputable def exX (t : ℝ) : ℝ :=
  (3 / 5 : ℝ) + Real.exp (-4 * t) - (3 / 5 : ℝ) * Real.exp (-5 * t)

lemma hasDerivAt_exp_affine (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a + b * s)) (Real.exp (a + b * t) * b) t := by
  have hlin : HasDerivAt (fun s : ℝ => a + b * s) b t := by
    have h := (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)
    simpa [Pi.add_def] using h
  have h := (Real.hasDerivAt_exp (a + b * t)).comp t hlin
  simpa [Function.comp_def] using h

lemma hasDerivAt_exp_mul (b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (b * s)) (Real.exp (b * t) * b) t := by
  simpa using hasDerivAt_exp_affine 0 b t

lemma exA_continuous : Continuous exA := by
  unfold exA; fun_prop

lemma exA_integrableOn : IntegrableOn exA (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h1 : IntegrableOn (fun t : ℝ => (3 / 2 : ℝ) * Real.exp (-2 * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
  have h2 : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-6 * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-6 : ℝ) < 0) 0).const_mul _
  exact h1.sub h2

lemma exA_pos : ∀ t ≥ 0, 0 < exA t := by
  intro t ht
  unfold exA
  have h1 : Real.exp (-6 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  linarith

lemma exA_hasDerivAt (t : ℝ) :
    HasDerivAt exA (-3 * Real.exp (-2 * t) + 3 * Real.exp (-6 * t)) t := by
  have h1 := (hasDerivAt_exp_mul (-2) t).const_mul (3 / 2 : ℝ)
  have h2 := (hasDerivAt_exp_mul (-6) t).const_mul (1 / 2 : ℝ)
  have hsub := h1.sub h2
  have heq : HasDerivAt exA
      ((3 / 2 : ℝ) * (Real.exp (-2 * t) * -2) - (1 / 2 : ℝ) * (Real.exp (-6 * t) * -6)) t :=
    hsub.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [exA])
  convert heq using 1
  ring

lemma exA_deriv2_neg : ∃ t > 0, deriv (deriv exA) t < 0 := by
  have hderiv : deriv exA = fun t => -3 * Real.exp (-2 * t) + 3 * Real.exp (-6 * t) := by
    ext t; exact (exA_hasDerivAt t).deriv
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [hderiv]
  have h1 := (hasDerivAt_exp_mul (-2) (1 / 4)).const_mul (-3 : ℝ)
  have h2 := (hasDerivAt_exp_mul (-6) (1 / 4)).const_mul (3 : ℝ)
  have hadd : HasDerivAt (fun t : ℝ => -3 * Real.exp (-2 * t) + 3 * Real.exp (-6 * t))
      ((-3 : ℝ) * (Real.exp (-2 * (1 / 4)) * -2) + (3 : ℝ) * (Real.exp (-6 * (1 / 4)) * -6))
      (1 / 4) :=
    (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp)
  have hd2 : HasDerivAt (fun t : ℝ => -3 * Real.exp (-2 * t) + 3 * Real.exp (-6 * t))
      (6 * Real.exp (-1 / 2) - 18 * Real.exp (-3 / 2)) (1 / 4) := by
    convert hadd using 1
    have r1 : (-2 : ℝ) * (1 / 4) = -1 / 2 := by norm_num
    have r2 : (-6 : ℝ) * (1 / 4) = -3 / 2 := by norm_num
    rw [r1, r2]; ring
  rw [hd2.deriv]
  have hexp1 : Real.exp (-1 / 2 : ℝ) = Real.exp (-3 / 2) * Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp1]
  have hlt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < Real.exp (-3 / 2) := Real.exp_pos _
  nlinarith

lemma exX_pos : ∀ t ≥ 0, 0 < exX t := by
  intro t ht
  unfold exX
  have h1 : Real.exp (-5 * t) ≤ Real.exp (-4 * t) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < Real.exp (-4 * t) := Real.exp_pos _
  linarith

lemma exX_solves : Solves exA exX := by
  refine ⟨(by unfold exX; fun_prop : Continuous exX).continuousOn, fun t _ht => ?_⟩
  let F : ℝ → ℝ := fun s =>
    (9 / 20 : ℝ) * Real.exp (-2 * t + 2 * s)
    - (3 / 4 : ℝ) * Real.exp (-2 * t - 2 * s)
    + (3 / 10 : ℝ) * Real.exp (-2 * t - 3 * s)
    - (1 / 20 : ℝ) * Real.exp (-6 * t + 6 * s)
    - (1 / 4 : ℝ) * Real.exp (-6 * t + 2 * s)
    + (3 / 10 : ℝ) * Real.exp (-6 * t + s)
  have hF_deriv : ∀ s, HasDerivAt F (exA (t - s) * exX s) s := by
    intro s
    have h1 := (hasDerivAt_exp_affine (-2 * t) 2 s).const_mul (9 / 20 : ℝ)
    have h2 := (hasDerivAt_exp_affine (-2 * t) (-2) s).const_mul (3 / 4 : ℝ)
    have h3 := (hasDerivAt_exp_affine (-2 * t) (-3) s).const_mul (3 / 10 : ℝ)
    have h4 := (hasDerivAt_exp_affine (-6 * t) 6 s).const_mul (1 / 20 : ℝ)
    have h5 := (hasDerivAt_exp_affine (-6 * t) 2 s).const_mul (1 / 4 : ℝ)
    have h6 := (hasDerivAt_exp_affine (-6 * t) 1 s).const_mul (3 / 10 : ℝ)
    have hsum : HasDerivAt F
        ((9 / 20 : ℝ) * (Real.exp (-2 * t + 2 * s) * 2)
        - (3 / 4 : ℝ) * (Real.exp (-2 * t + -2 * s) * -2)
        + (3 / 10 : ℝ) * (Real.exp (-2 * t + -3 * s) * -3)
        - (1 / 20 : ℝ) * (Real.exp (-6 * t + 6 * s) * 6)
        - (1 / 4 : ℝ) * (Real.exp (-6 * t + 2 * s) * 2)
        + (3 / 10 : ℝ) * (Real.exp (-6 * t + 1 * s) * 1)) s :=
      (((((h1.sub h2).add h3).sub h4).sub h5).add h6).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp only [F, Pi.add_apply, Pi.sub_apply]; ring_nf)
    convert hsum using 1
    unfold exA exX
    have e1 : Real.exp (-2 * (t - s)) = Real.exp (-2 * t + 2 * s) := by congr 1; ring
    have e2 : Real.exp (-2 * (t - s)) * Real.exp (-4 * s) = Real.exp (-2 * t + -2 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-2 * (t - s)) * Real.exp (-5 * s) = Real.exp (-2 * t + -3 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-6 * (t - s)) = Real.exp (-6 * t + 6 * s) := by congr 1; ring
    have e5 : Real.exp (-6 * (t - s)) * Real.exp (-4 * s) = Real.exp (-6 * t + 2 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e6 : Real.exp (-6 * (t - s)) * Real.exp (-5 * s) = Real.exp (-6 * t + 1 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
    ring
  have hint : ∫ s in (0 : ℝ)..t, exA (t - s) * exX s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF_deriv s)
      ((by unfold exA exX; fun_prop : Continuous fun s => exA (t - s) * exX s).intervalIntegrable _ _)
  rw [hint]
  have hF0 : F 0 = 0 := by
    simp only [F, mul_zero, add_zero, sub_zero]
    ring
  have hFt : F t = 1 - exX t := by
    simp only [F, exX]
    have r1 : -2 * t + 2 * t = 0 := by ring
    have r2 : -2 * t - 2 * t = -4 * t := by ring
    have r3 : -2 * t - 3 * t = -5 * t := by ring
    have r4 : -6 * t + 6 * t = 0 := by ring
    have r5 : -6 * t + 2 * t = -4 * t := by ring
    have r6 : -6 * t + t = -5 * t := by ring
    rw [r1, r2, r3, r4, r5, r6, Real.exp_zero]
    ring
  linarith

lemma exX_logConvex : LogConvex exX := by
  refine ⟨exX_pos, ?_⟩
  let x' : ℝ → ℝ := fun t => -4 * Real.exp (-4 * t) + 3 * Real.exp (-5 * t)
  let x'' : ℝ → ℝ := fun t => 16 * Real.exp (-4 * t) - 15 * Real.exp (-5 * t)
  have hx_deriv : ∀ t, HasDerivAt exX (x' t) t := fun t => by
    have h1 := hasDerivAt_exp_mul (-4) t
    have h2 := (hasDerivAt_exp_mul (-5) t).const_mul (3 / 5 : ℝ)
    have h : HasDerivAt exX
        (0 + Real.exp (-4 * t) * -4 - (3 / 5 : ℝ) * (Real.exp (-5 * t) * -5)) t :=
      (((hasDerivAt_const t (3 / 5 : ℝ)).add h1).sub h2).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp [exX])
    convert h using 1
    dsimp only [x']; ring
  have hx'_deriv : ∀ t, HasDerivAt x' (x'' t) t := fun t => by
    have h1 := (hasDerivAt_exp_mul (-4) t).const_mul (-4 : ℝ)
    have h2 := (hasDerivAt_exp_mul (-5) t).const_mul (3 : ℝ)
    have h : HasDerivAt x'
        ((-4 : ℝ) * (Real.exp (-4 * t) * -4) + (3 : ℝ) * (Real.exp (-5 * t) * -5)) t :=
      (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [x'])
    convert h using 1
    dsimp only [x'']; ring
  have hlog_deriv : ∀ t ≥ 0, HasDerivAt (Real.log ∘ exX) (x' t / exX t) t := fun t ht =>
    (hx_deriv t).log (exX_pos t ht).ne'
  have hlog_deriv_eq : EqOn (deriv (Real.log ∘ exX)) (fun t => x' t / exX t) (Ioi 0) :=
    fun t ht => (hlog_deriv t ht.le).deriv
  have hlog_deriv2 : ∀ t > 0,
      HasDerivAt (deriv (Real.log ∘ exX)) ((x'' t * exX t - x' t * x' t) / exX t ^ 2) t := by
    intro t ht
    have hquot : HasDerivAt (fun u => x' u / exX u)
        ((x'' t * exX t - x' t * x' t) / exX t ^ 2) t :=
      (hx'_deriv t).div (hx_deriv t) (exX_pos t ht.le).ne'
    exact hquot.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hlog_deriv_eq)
  have hcont : ContinuousOn (Real.log ∘ exX) (Ici 0) :=
    ((by unfold exX; fun_prop : Continuous exX).continuousOn).log fun t ht => (exX_pos t ht).ne'
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont ?_ ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (hlog_deriv t ht.le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht => (hlog_deriv2 t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    change 0 ≤ deriv (deriv (Real.log ∘ exX)) t
    rw [(hlog_deriv2 t ht0).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    set u : ℝ := Real.exp (-4 * t)
    set v : ℝ := Real.exp (-5 * t)
    have hv_le_u : v ≤ u := Real.exp_le_exp.mpr (by linarith)
    have hv_le_one : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hu_pos : 0 ≤ u := (Real.exp_pos _).le
    have hnum : x'' t * exX t - x' t * x' t =
        (3 / 5 : ℝ) * (15 * (u - v) + u * (1 - v)) := by
      simp only [x'', x', exX, u, v]; ring
    rw [hnum]
    nlinarith

end OMA.P_mo_92074

theorem OMA.solution : type_of% @OMA.S_mo_92074.main := by
  refine ⟨fun a ha => ?_, OMA.P_mo_92074.exA, OMA.P_mo_92074.exX,
    OMA.P_mo_92074.exA_continuous, OMA.P_mo_92074.exA_integrableOn,
    OMA.P_mo_92074.exA_pos, OMA.P_mo_92074.exA_deriv2_neg,
    OMA.P_mo_92074.exX_solves, OMA.P_mo_92074.exX_logConvex⟩
  refine ⟨OMA.P_mo_92074.solves_kernelSum ha,
    fun x hx => OMA.P_mo_92074.eqOn_kernelSum_of_solves ha hx,
    OMA.P_mo_92074.exists_solves_logConvex_iff_passes ha,
    fun T hT => ?_⟩
  rcases OMA.P_mo_92074.exists_damping ha hT with ⟨c, hc, hI⟩
  exact ⟨c, hc, hI, OMA.P_mo_92074.tail_bound_of_damping ha hT hc hI⟩
