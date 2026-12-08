import OMAStatements.S_mo_79864

open OMA.S_mo_79864

namespace OMA.P_mo_79864

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### 1. Basic constants and the oscillating H^(1/2) function f -/

noncomputable def r : ℝ := Real.exp (-Real.exp Real.pi)

lemma r_pos : 0 < r := Real.exp_pos _

lemma exp_pi_gt_one : 1 < Real.exp Real.pi := by
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr Real.pi_pos

lemma r_lt_half : r < 1 / 2 := by
  have h1 : 1 < Real.exp Real.pi := exp_pi_gt_one
  have h2 : Real.exp (-Real.exp Real.pi) < Real.exp (-1) :=
    Real.exp_lt_exp.mpr (by linarith)
  have h3 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity)]
    have := Real.exp_one_gt_d9
    linarith
  exact h2.trans h3

lemma r_lt_one : r < 1 := r_lt_half.trans (by norm_num)

lemma log_one_div_r : Real.log (1 / r) = Real.exp Real.pi := by
  rw [r, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

lemma log_log_one_div_r : Real.log (Real.log (1 / r)) = Real.pi := by
  rw [log_one_div_r, Real.log_exp]

noncomputable def f (x : ℝ) : ℝ :=
  if x = 0 ∨ r < |x| then 0
  else (1 / 4) * Real.sin (Real.log (Real.log (1 / |x|)))

lemma f_even (x : ℝ) : f (-x) = f x := by
  simp [f]

lemma f_abs_le (x : ℝ) : |f x| ≤ 1 / 4 := by
  unfold f
  split_ifs
  · norm_num
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hsin : |Real.sin (Real.log (Real.log (1 / |x|)))| ≤ 1 := Real.abs_sin_le_one _
    linarith

lemma f_eq_zero_of_gt {x : ℝ} (hx : r < |x|) : f x = 0 := by
  simp [f, hx]

lemma f_r : f r = 0 := by
  unfold f
  have hr0 : r ≠ 0 := r_pos.ne'
  have hrr : ¬ r < |r| := by rw [abs_of_pos r_pos]; exact lt_irrefl _
  rw [if_neg (by tauto), abs_of_pos r_pos, log_log_one_div_r, Real.sin_pi, mul_zero]

lemma f_measurable : Measurable f := by
  unfold f
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_singleton 0).union (measurableSet_lt measurable_const measurable_abs)
  · exact measurable_const.mul
      (Real.measurable_sin.comp (Real.measurable_log.comp
        (Real.measurable_log.comp (measurable_const.div measurable_abs))))

lemma f_continuousOn_Ioo : ContinuousOn f (Ioo 0 r) := by
  have heq : EqOn f (fun x => (1 / 4) * Real.sin (Real.log (Real.log (1 / x)))) (Ioo 0 r) := by
    intro x hx
    unfold f
    have hx0 : x ≠ 0 := hx.1.ne'
    have hxr : ¬ r < |x| := by rw [abs_of_pos hx.1]; exact not_lt.mpr hx.2.le
    rw [if_neg (by tauto), abs_of_pos hx.1]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul (Real.continuous_sin.comp_continuousOn ?_)
  refine Real.continuousOn_log.comp ?_ ?_
  · refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id ?_) ?_
    · intro x hx; exact hx.1.ne'
    · intro x hx; exact div_ne_zero one_ne_zero hx.1.ne'
  · intro x hx
    have h1 : 1 < 1 / x := by
      rw [one_lt_div hx.1]
      exact hx.2.trans r_lt_one
    exact (Real.log_pos h1).ne'

lemma f_diff_bound {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hxr : x ≤ r) :
    |f x - f y| ≤ (1 / 4) * (Real.log (x / y) / Real.log (1 / x)) := by
  have hx : 0 < x := hy.trans_le hyx
  have hfx : f x = (1 / 4) * Real.sin (Real.log (Real.log (1 / x))) := by
    unfold f
    rw [if_neg (by rw [abs_of_pos hx]; push_neg; exact ⟨hx.ne', hxr⟩), abs_of_pos hx]
  have hfy : f y = (1 / 4) * Real.sin (Real.log (Real.log (1 / y))) := by
    unfold f
    rw [if_neg (by rw [abs_of_pos hy]; push_neg; exact ⟨hy.ne', hyx.trans hxr⟩), abs_of_pos hy]
  rw [hfx, hfy, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  gcongr
  have hsin := Real.abs_sin_sub_sin_le (Real.log (Real.log (1 / x))) (Real.log (Real.log (1 / y)))
  have h1x : 1 < 1 / x := by rw [one_lt_div hx]; exact hxr.trans_lt r_lt_one
  have h1y : 1 < 1 / y := by rw [one_lt_div hy]; exact (hyx.trans hxr).trans_lt r_lt_one
  have hlx : 0 < Real.log (1 / x) := Real.log_pos h1x
  have hly : 0 < Real.log (1 / y) := Real.log_pos h1y
  have hlxy : Real.log (1 / x) ≤ Real.log (1 / y) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hy hyx)
  have hll : Real.log (Real.log (1 / x)) ≤ Real.log (Real.log (1 / y)) :=
    Real.log_le_log hlx hlxy
  calc |Real.sin (Real.log (Real.log (1 / x))) - Real.sin (Real.log (Real.log (1 / y)))|
      ≤ |Real.log (Real.log (1 / x)) - Real.log (Real.log (1 / y))| := hsin
    _ = Real.log (Real.log (1 / y)) - Real.log (Real.log (1 / x)) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hll)]
    _ = Real.log (Real.log (1 / y) / Real.log (1 / x)) := by
        rw [Real.log_div hly.ne' hlx.ne']
    _ ≤ Real.log (1 / y) / Real.log (1 / x) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hly hlx)
    _ = (Real.log (1 / y) - Real.log (1 / x)) / Real.log (1 / x) := by
        field_simp [hlx.ne']
    _ = Real.log (x / y) / Real.log (1 / x) := by
        congr 1
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp [hx.ne', hy.ne']

/-! ### 2. The balancing tent h and combined density perturbation g -/

lemma intervalIntegrable_of_abs_le {u : ℝ → ℝ} (hu : Measurable u) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) (a b : ℝ) : IntervalIntegrable u volume a b := by
  constructor <;>
  · refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne))
      hu.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hM x

noncomputable def c : ℝ := ∫ t in (-r)..r, f t

lemma abs_c_le : |c| ≤ 1 / 4 := by
  have h1 : ‖∫ t in (-r)..r, f t‖ ≤ (1 / 4) * |r - (-r)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [Real.norm_eq_abs]; exact f_abs_le t
  rw [Real.norm_eq_abs] at h1
  have hr2 : |r - (-r)| = 2 * r := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith [r_pos])]
  rw [hr2] at h1
  unfold c
  linarith [r_lt_half]

noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |x - 3|)

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

lemma tent_le_one (x : ℝ) : tent x ≤ 1 := by
  unfold tent
  exact max_le (by norm_num) (by linarith [abs_nonneg (x - 3)])

lemma tent_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Icc 2 4) : tent x = 0 := by
  unfold tent
  apply max_eq_left
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma tent_lipschitz (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  unfold tent
  calc |max 0 (1 - |x - 3|) - max 0 (1 - |y - 3|)|
      ≤ |(1 - |x - 3|) - (1 - |y - 3|)| := by
        rw [max_comm 0, max_comm 0]
        exact abs_max_sub_max_le_abs _ _ _
    _ = abs (|y - 3| - |x - 3|) := by congr 1; ring
    _ ≤ |(y - 3) - (x - 3)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |x - y| := by rw [abs_sub_comm]; congr 1; ring

lemma tent_continuous : Continuous tent :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)

lemma integral_tent : ∫ t in (2 : ℝ)..4, tent t = 1 := by
  have h1 : IntervalIntegrable tent volume 2 3 := tent_continuous.intervalIntegrable _ _
  have h2 : IntervalIntegrable tent volume 3 4 := tent_continuous.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have i1 : ∫ t in (2 : ℝ)..3, tent t = 1 / 2 := by
    have heq : EqOn tent (fun t => t - 2) (uIcc 2 3) := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      unfold tent
      rw [abs_of_nonpos (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
      ring
    rw [intervalIntegral.integral_congr heq]
    simp [integral_sub, integral_id, integral_const]
    norm_num
  have i2 : ∫ t in (3 : ℝ)..4, tent t = 1 / 2 := by
    have heq : EqOn tent (fun t => 4 - t) (uIcc 3 4) := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
      unfold tent
      rw [abs_of_nonneg (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
      ring
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub (f := fun _ => (4 : ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  linarith

noncomputable def h (x : ℝ) : ℝ := -c * tent x

lemma h_abs_le (x : ℝ) : |h x| ≤ 1 / 4 := by
  unfold h
  rw [abs_mul, abs_neg, abs_of_nonneg (tent_nonneg x)]
  calc |c| * tent x ≤ (1 / 4) * 1 := mul_le_mul abs_c_le (tent_le_one x) (tent_nonneg x) (by norm_num)
    _ = 1 / 4 := by ring

lemma h_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Icc 2 4) : h x = 0 := by
  simp [h, tent_eq_zero_of_not_mem hx]

lemma h_lipschitz (x y : ℝ) : |h x - h y| ≤ |x - y| := by
  unfold h
  rw [← mul_sub, abs_mul, abs_neg]
  calc |c| * |tent x - tent y| ≤ 1 * |x - y| :=
        mul_le_mul (abs_c_le.trans (by norm_num)) (tent_lipschitz x y) (abs_nonneg _) (by norm_num)
    _ = |x - y| := one_mul _

lemma h_measurable : Measurable h :=
  measurable_const.mul tent_continuous.measurable

noncomputable def g (x : ℝ) : ℝ := f x + h x

lemma g_measurable : Measurable g := f_measurable.add h_measurable

lemma g_abs_le (x : ℝ) : |g x| ≤ 1 / 4 := by
  unfold g
  by_cases hx : r < |x|
  · rw [f_eq_zero_of_gt hx, zero_add]; exact h_abs_le x
  · have hnot : x ∉ Icc 2 4 := by
      intro hm
      have : r < |x| := by
        rw [abs_of_pos (by linarith [hm.1])]
        linarith [hm.1, r_lt_one]
      exact hx this
    rw [h_eq_zero_of_not_mem hnot, add_zero]; exact f_abs_le x

lemma g_eq_zero_of_gt {x : ℝ} (hx : 4 < |x|) : g x = 0 := by
  unfold g
  have hf : f x = 0 := f_eq_zero_of_gt (r_lt_one.trans (by linarith))
  have hh : h x = 0 := h_eq_zero_of_not_mem fun hm => by
    rw [abs_of_pos (by linarith [hm.1])] at hx; linarith [hm.2]
  rw [hf, hh, add_zero]

lemma g_eq_f_on_Ioo {x : ℝ} (hx : x ∈ Ioo 0 r) : g x = f x := by
  unfold g
  have hh : h x = 0 := h_eq_zero_of_not_mem fun hm => by linarith [hm.1, hx.2, r_lt_one]
  rw [hh, add_zero]

lemma g_intervalIntegrable (a b : ℝ) : IntervalIntegrable g volume a b :=
  intervalIntegrable_of_abs_le g_measurable g_abs_le a b

lemma integral_g_neg4_4 : ∫ t in (-4 : ℝ)..4, g t = 0 := by
  have hf_int : ∀ a b, IntervalIntegrable f volume a b :=
    intervalIntegrable_of_abs_le f_measurable f_abs_le
  have hh_int : ∀ a b, IntervalIntegrable h volume a b :=
    intervalIntegrable_of_abs_le h_measurable h_abs_le
  unfold g
  rw [intervalIntegral.integral_add (hf_int _ _) (hh_int _ _)]
  have hf_eq : ∫ t in (-4 : ℝ)..4, f t = c := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int (-4) (-r)) (hf_int (-r) 4),
      ← intervalIntegral.integral_add_adjacent_intervals (hf_int (-r) r) (hf_int r 4)]
    have h1 : ∫ t in (-4 : ℝ)..(-r), f t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [r_lt_one] : (-4 : ℝ) ≤ -r)]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases htr : t = -r
      · subst htr; rw [f_even, f_r]; rfl
      · exact f_eq_zero_of_gt (by rw [abs_of_neg (by linarith [ht.2, r_pos])]; linarith [lt_of_le_of_ne ht.2 htr])
    have h2 : ∫ t in r..4, f t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [r_lt_one] : r ≤ 4)]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact f_eq_zero_of_gt (by rw [abs_of_pos (by linarith [ht.1, r_pos])]; exact ht.1)
    rw [h1, h2, zero_add, add_zero]; rfl
  have hh_eq : ∫ t in (-4 : ℝ)..4, h t = -c := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hh_int (-4) 2) (hh_int 2 4)]
    have h1 : ∫ t in (-4 : ℝ)..2, h t = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 2)]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases ht2 : t = 2
      · subst ht2; simp [h, tent]; norm_num
      · exact h_eq_zero_of_not_mem (fun hm => by linarith [lt_of_le_of_ne ht.2 ht2, hm.1])
    have h2 : ∫ t in (2 : ℝ)..4, h t = -c := by
      unfold h
      rw [intervalIntegral.integral_const_mul, integral_tent, mul_one]
    rw [h1, h2, zero_add]
  rw [hf_eq, hh_eq, add_neg_cancel]

/-! ### 3. The homeomorphism phi -/

noncomputable def phiFun (x : ℝ) : ℝ := x + ∫ t in (-4 : ℝ)..x, g t

lemma phiFun_sub (x y : ℝ) : phiFun x - phiFun y = (x - y) + ∫ t in y..x, g t := by
  unfold phiFun
  have h := intervalIntegral.integral_add_adjacent_intervals
    (g_intervalIntegrable (-4) y) (g_intervalIntegrable y x)
  linarith

lemma phiFun_lower_bound {y x : ℝ} (hyx : y ≤ x) :
    (3 / 4) * (x - y) ≤ phiFun x - phiFun y := by
  rw [phiFun_sub]
  have h1 : ∫ t in y..x, (-1 / 4 : ℝ) ≤ ∫ t in y..x, g t :=
    intervalIntegral.integral_mono_on hyx intervalIntegrable_const (g_intervalIntegrable y x)
      fun t _ => by linarith [(abs_le.mp (g_abs_le t)).1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

lemma phiFun_upper_bound {y x : ℝ} (hyx : y ≤ x) :
    phiFun x - phiFun y ≤ (5 / 4) * (x - y) := by
  rw [phiFun_sub]
  have h1 : ∫ t in y..x, g t ≤ ∫ t in y..x, (1 / 4 : ℝ) :=
    intervalIntegral.integral_mono_on hyx (g_intervalIntegrable y x) intervalIntegrable_const
      fun t _ => by linarith [(abs_le.mp (g_abs_le t)).2]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

lemma phiFun_strictMono : StrictMono phiFun := by
  intro y x hyx
  have := phiFun_lower_bound hyx.le
  linarith

lemma phiFun_lipschitz : LipschitzWith (5 / 4 : NNReal) phiFun := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (phiFun_strictMono.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact_mod_cast phiFun_upper_bound h
  · rw [abs_sub_comm (phiFun x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (phiFun_strictMono.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact_mod_cast phiFun_upper_bound h

lemma phiFun_continuous : Continuous phiFun := phiFun_lipschitz.continuous

lemma phiFun_eq_self {x : ℝ} (hx : 4 < |x|) : phiFun x = x := by
  unfold phiFun
  suffices ∫ t in (-4 : ℝ)..x, g t = 0 by linarith
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [abs_of_neg hx0] at hx
    rw [intervalIntegral.integral_symm]
    suffices ∫ t in x..(-4 : ℝ), g t = 0 by linarith
    rw [intervalIntegral.integral_of_le (by linarith : x ≤ -4)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases ht4 : t = -4
    · subst ht4
      unfold g
      rw [f_eq_zero_of_gt (by norm_num; linarith [r_lt_one]),
        h_eq_zero_of_not_mem (by norm_num), add_zero]; rfl
    · exact g_eq_zero_of_gt (by rw [abs_of_neg (by linarith [ht.2])]; linarith [lt_of_le_of_ne ht.2 ht4])
  · rw [abs_of_nonneg hx0] at hx
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (g_intervalIntegrable (-4) 4) (g_intervalIntegrable 4 x), integral_g_neg4_4, zero_add]
    rw [intervalIntegral.integral_of_le (by linarith : (4 : ℝ) ≤ x)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact g_eq_zero_of_gt (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)

lemma phiFun_surjective : Function.Surjective phiFun := by
  intro y
  let M : ℝ := max 5 (|y| + 1)
  have hM4 : 4 < M := by dsimp [M]; linarith [le_max_left (5 : ℝ) (|y| + 1)]
  have hMpos : 0 < M := by linarith
  have hneg : phiFun (-M) = -M := phiFun_eq_self (by rw [abs_neg, abs_of_pos hMpos]; exact hM4)
  have hpos : phiFun M = M := phiFun_eq_self (by rw [abs_of_pos hMpos]; exact hM4)
  have hy_mem : y ∈ Icc (phiFun (-M)) (phiFun M) := by
    rw [hneg, hpos]
    have hyM : |y| ≤ M := by dsimp [M]; linarith [le_max_right (5 : ℝ) (|y| + 1)]
    exact abs_le.mp hyM
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) phiFun_continuous.continuousOn hy_mem
  exact ⟨x, hx⟩

noncomputable def phiOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective phiFun phiFun_strictMono phiFun_surjective

noncomputable def phi : ℝ ≃ₜ ℝ := phiOrderIso.toHomeomorph

lemma phi_apply (x : ℝ) : phi x = phiFun x := rfl

/-! ### 4. Proof that phi is not C^1 -/

lemma hasDerivAt_phi_on_Ioo {x : ℝ} (hx : x ∈ Ioo 0 r) :
    HasDerivAt (phi : ℝ → ℝ) (1 + f x) x := by
  have heq : (phi : ℝ → ℝ) = fun t => t + ∫ s in (-4 : ℝ)..t, g s := rfl
  rw [heq]
  have hgf : g =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact g_eq_f_on_Ioo ht
  have hcont_g : ContinuousAt g x :=
    (f_continuousOn_Ioo.continuousAt (Ioo_mem_nhds hx.1 hx.2)).congr hgf.symm
  have hd : HasDerivAt (fun t => ∫ s in (-4 : ℝ)..t, g s) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (g_intervalIntegrable (-4) x)
      g_measurable.stronglyMeasurable.stronglyMeasurableAtFilter hcont_g
  rw [g_eq_f_on_Ioo hx] at hd
  exact (hasDerivAt_id x).add hd

lemma phi_not_contDiff : ¬ ContDiff ℝ 1 (phi : ℝ → ℝ) := by
  intro hc
  have hcont : Continuous (deriv (phi : ℝ → ℝ)) := hc.continuous_deriv_one
  let xn : ℕ → ℝ := fun n => Real.exp (-Real.exp (Real.pi / 2 + 2 * Real.pi * (n + 1 : ℝ)))
  let yn : ℕ → ℝ := fun n => Real.exp (-Real.exp (3 * Real.pi / 2 + 2 * Real.pi * (n + 1 : ℝ)))
  have hxn_mem : ∀ n, xn n ∈ Ioo 0 r := fun n => by
    refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr ?_))⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hyn_mem : ∀ n, yn n ∈ Ioo 0 r := fun n => by
    refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr ?_))⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hxn_deriv : ∀ n, deriv (phi : ℝ → ℝ) (xn n) = 5 / 4 := fun n => by
    rw [(hasDerivAt_phi_on_Ioo (hxn_mem n)).deriv]
    have hmem := hxn_mem n
    unfold f
    rw [if_neg (by rw [abs_of_pos hmem.1]; push_neg; exact ⟨hmem.1.ne', hmem.2.le⟩),
      abs_of_pos hmem.1]
    have hll : Real.log (Real.log (1 / xn n)) = Real.pi / 2 + 2 * Real.pi * (n + 1 : ℝ) := by
      dsimp [xn]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_exp]
    rw [hll]
    have hsin : Real.sin (Real.pi / 2 + 2 * Real.pi * (n + 1 : ℝ)) = 1 := by
      rw [show (2 * Real.pi * (n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hsin]; norm_num
  have hyn_deriv : ∀ n, deriv (phi : ℝ → ℝ) (yn n) = 3 / 4 := fun n => by
    rw [(hasDerivAt_phi_on_Ioo (hyn_mem n)).deriv]
    have hmem := hyn_mem n
    unfold f
    rw [if_neg (by rw [abs_of_pos hmem.1]; push_neg; exact ⟨hmem.1.ne', hmem.2.le⟩),
      abs_of_pos hmem.1]
    have hll : Real.log (Real.log (1 / yn n)) = 3 * Real.pi / 2 + 2 * Real.pi * (n + 1 : ℝ) := by
      dsimp [yn]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_exp]
    rw [hll]
    have hsin : Real.sin (3 * Real.pi / 2 + 2 * Real.pi * (n + 1 : ℝ)) = -1 := by
      rw [show (2 * Real.pi * (n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi]
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin]; norm_num
  have hxn_tendsto : Tendsto xn atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp ?_))
    have : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    exact tendsto_atTop_add_const_left atTop (Real.pi / 2)
      (Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) this)
  have hyn_tendsto : Tendsto yn atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp ?_))
    have : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    exact tendsto_atTop_add_const_left atTop (3 * Real.pi / 2)
      (Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) this)
  have hlim1 : Tendsto (fun n => deriv (phi : ℝ → ℝ) (xn n)) atTop (𝓝 (deriv (phi : ℝ → ℝ) 0)) :=
    (hcont.tendsto 0).comp hxn_tendsto
  have hlim2 : Tendsto (fun n => deriv (phi : ℝ → ℝ) (yn n)) atTop (𝓝 (deriv (phi : ℝ → ℝ) 0)) :=
    (hcont.tendsto 0).comp hyn_tendsto
  simp_rw [hxn_deriv] at hlim1
  simp_rw [hyn_deriv] at hlim2
  have eq1 : (5 / 4 : ℝ) = deriv (phi : ℝ → ℝ) 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  have eq2 : (3 / 4 : ℝ) = deriv (phi : ℝ → ℝ) 0 := tendsto_nhds_unique tendsto_const_nhds hlim2
  linarith

/-! ### 5. Measure and Radon-Nikodym properties of phi -/

noncomputable def densFun (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + g x)

lemma densFun_measurable : Measurable densFun :=
  ENNReal.measurable_ofReal.comp (measurable_const.add g_measurable)

lemma densFun_le : ∀ x, densFun x ≤ ENNReal.ofReal (5 / 4) := fun x =>
  ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (g_abs_le x)).2])

lemma densFun_ge : ∀ x, ENNReal.ofReal (3 / 4) ≤ densFun x := fun x =>
  ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (g_abs_le x)).1])

lemma isLocallyFinite_withDensity : IsLocallyFiniteMeasure (volume.withDensity densFun) := by
  refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [withDensity_apply _ measurableSet_Ioo]
  calc ∫⁻ t in Ioo (x - 1) (x + 1), densFun t
      ≤ ∫⁻ _ in Ioo (x - 1) (x + 1), ENNReal.ofReal (5 / 4) :=
        lintegral_mono fun t => densFun_le t
    _ = ENNReal.ofReal (5 / 4) * volume (Ioo (x - 1) (x + 1)) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top

lemma pullbackVolume_eq_withDensity :
    pullbackVolume phi = volume.withDensity densFun := by
  haveI : IsLocallyFiniteMeasure (volume.withDensity densFun) := isLocallyFinite_withDensity
  refine (Measure.ext_of_Ioc (volume.withDensity densFun) (pullbackVolume phi) fun a b hab => ?_).symm
  rw [withDensity_apply _ measurableSet_Ioc, pullbackVolume,
    Measure.map_apply phi.symm.continuous.measurable measurableSet_Ioc]
  have hpre : (phi.symm : ℝ → ℝ) ⁻¹' Ioc a b = Ioc (phi a) (phi b) := by
    ext y
    simp only [mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by have := phiOrderIso.strictMono h1; simpa [phi] using this,
        by have := phiOrderIso.monotone h2; simpa [phi] using this⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := phiOrderIso.symm.strictMono h1; simpa [phi] using this,
        by have := phiOrderIso.symm.monotone h2; simpa [phi] using this⟩
  rw [hpre, Real.volume_Ioc]
  have hdiff : phi b - phi a = ∫ t in Ioc a b, (1 + g t) := by
    rw [phi_apply, phi_apply, phiFun_sub, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_add intervalIntegrable_const (g_intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hdiff]
  have hint : IntegrableOn (fun t => 1 + g t) (Ioc a b) volume :=
    (intervalIntegrable_const.add (g_intervalIntegrable a b)).1
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t => by show (0 : ℝ) ≤ 1 + g t; linarith [(abs_le.mp (g_abs_le t)).1])).symm

lemma pullbackVolume_ac_volume : (pullbackVolume phi).AbsolutelyContinuous volume := by
  rw [pullbackVolume_eq_withDensity]
  exact withDensity_absolutelyContinuous volume densFun

lemma volume_ac_pullbackVolume : (volume : Measure ℝ).AbsolutelyContinuous (pullbackVolume phi) := by
  rw [pullbackVolume_eq_withDensity]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [withDensity_apply _ hs] at h0
  have hle : ENNReal.ofReal (3 / 4) * volume s ≤ 0 := by
    calc ENNReal.ofReal (3 / 4) * volume s
        = ∫⁻ _ in s, ENNReal.ofReal (3 / 4) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in s, densFun t := lintegral_mono fun t => densFun_ge t
      _ = 0 := h0
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  rcases mul_eq_zero.mp (le_antisymm hle (zero_le')) with h1 | h2
  · exact absurd h1 hpos.ne'
  · exact h2

lemma density_ae_eq : density phi =ᵐ[volume] fun x => 1 + g x := by
  have hrn : (pullbackVolume phi).rnDeriv volume =ᵐ[volume] densFun := by
    rw [pullbackVolume_eq_withDensity]
    exact Measure.rnDeriv_withDensity volume densFun_measurable
  filter_upwards [hrn] with x hx
  unfold density
  rw [hx, densFun, ENNReal.toReal_ofReal (by linarith [(abs_le.mp (g_abs_le x)).1])]

/-! ### 6. Elementary 1D lintegrals and H^(1/2) seminorm finiteness -/

lemma lintegral_comp_mul_left (a : ℝ) (ha : 0 < a) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ u, F (a * u) = ENNReal.ofReal a⁻¹ * ∫⁻ y, F y := by
  rw [← lintegral_map hF (measurable_const_mul a), Real.map_volume_mul_left ha.ne',
    lintegral_smul_measure, abs_of_pos (inv_pos.mpr ha)]
  rfl

lemma lintegral_Ioi_inv_sq (c : ℝ) (hc : 0 < c) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (1 / x ^ 2) = ENNReal.ofReal (1 / c) := by
  have heq : EqOn (fun x : ℝ => 1 / x ^ 2) (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi c) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := hc.trans hx
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
  have hint : IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ioi c) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc).congr_fun heq.symm measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
    setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hc]
  congr 1
  rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  ring

lemma lintegral_Ioi_inv_cube (c : ℝ) (hc : 0 < c) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (1 / x ^ 3) = ENNReal.ofReal (1 / (2 * c ^ 2)) := by
  have heq : EqOn (fun x : ℝ => 1 / x ^ 3) (fun x : ℝ => x ^ (-3 : ℝ)) (Ioi c) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := hc.trans hx
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
  have hint : IntegrableOn (fun x : ℝ => 1 / x ^ 3) (Ioi c) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hc).congr_fun heq.symm measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => div_nonneg zero_le_one (pow_nonneg (hc.trans hx).le 3)),
    setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (a := -3) (by norm_num) hc]
  congr 1
  rw [show (-3 + 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast]
  field_simp [hc.ne']
  norm_num

lemma log_inv_le_four_rpow {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.log (1 / u) ≤ 4 * u ^ (-1 / 4 : ℝ) := by
  have ht : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu).mpr hu1)
  have hexp : Real.log (1 / u) / 4 + 1 ≤ Real.exp (Real.log (1 / u) / 4) :=
    Real.add_one_le_exp _
  have hrpow : Real.exp (Real.log (1 / u) / 4) = u ^ (-1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hu, one_div, Real.log_inv]
    congr 1; ring
  linarith

lemma lintegral_Ioo_log_div_sq_lt_top :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2) < ⊤ := by
  have hsplit : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 := by
    ext u; simp only [mem_Ioo, mem_Ioc, mem_union]; constructor
    · intro ⟨h1, h2⟩; rcases le_or_gt u (1 / 2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hsplit]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hbound : ∀ u ∈ Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2) ≤
          ENNReal.ofReal (64 * u ^ (-1 / 2 : ℝ)) := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      have h1 : Real.log (1 / u) ≤ 4 * u ^ (-1 / 4 : ℝ) :=
        log_inv_le_four_rpow hu.1 (hu.2.trans (by norm_num))
      have h1nonneg : 0 ≤ Real.log (1 / u) :=
        Real.log_nonneg ((one_le_div hu.1).mpr (hu.2.trans (by norm_num)))
      have hsq : (Real.log (1 / u)) ^ 2 ≤ 16 * u ^ (-1 / 2 : ℝ) := by
        calc (Real.log (1 / u)) ^ 2
            ≤ (4 * u ^ (-1 / 4 : ℝ)) ^ 2 := sq_le_sq' (by linarith) h1
          _ = 16 * (u ^ (-1 / 4 : ℝ) * u ^ (-1 / 4 : ℝ)) := by ring
          _ = 16 * u ^ (-1 / 2 : ℝ) := by
              rw [← Real.rpow_add hu.1]; norm_num
      have hden : (1 / 4 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith [hu.2]
      rw [div_le_iff₀ (by positivity : 0 < (1 - u) ^ 2)]
      nlinarith [Real.rpow_nonneg hu.1.le (-1 / 2 : ℝ)]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hbound) ?_
    have hint : IntegrableOn (fun u : ℝ => 64 * u ^ (-1 / 2 : ℝ)) (Ioc 0 (1 / 2)) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (r := -1 / 2)
        (by norm_num)).1).const_mul 64
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        mul_nonneg (by norm_num) (Real.rpow_nonneg hu.1.le _))]
    exact ENNReal.ofReal_lt_top
  · have hbound : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2) ≤ ENNReal.ofReal 4 := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      have hu0 : 0 < u := by linarith [hu.1]
      have h1 : Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / u - 1 = (1 - u) / u := by field_simp [hu0.ne']
      have h3 : (1 - u) / u ≤ 2 * (1 - u) := by
        rw [div_le_iff₀ hu0]; nlinarith [hu.1, hu.2]
      have hnonneg : 0 ≤ Real.log (1 / u) :=
        Real.log_nonneg ((one_le_div hu0).mpr hu.2.le)
      have hsq : (Real.log (1 / u)) ^ 2 ≤ 4 * (1 - u) ^ 2 := by
        calc (Real.log (1 / u)) ^ 2 ≤ (2 * (1 - u)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          _ = 4 * (1 - u) ^ 2 := by ring
      rw [div_le_iff₀ (by nlinarith [hu.2] : 0 < (1 - u) ^ 2)]
      exact hsq
    calc ∫⁻ u in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2)
        ≤ ∫⁻ _ in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal 4 := setLIntegral_mono' measurableSet_Ioo hbound
      _ = ENNReal.ofReal 4 * volume (Ioo (1 / 2 : ℝ) 1) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top

lemma lintegral_Ioo_inv_mul_log_sq_lt_top :
    ∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2)) < ⊤ := by
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2))
  let s : ℕ → Set ℝ := fun n => Ioc (r / (n + 2 : ℝ)) r
  have hs_mono : Monotone s := fun m n hmn =>
    Ioc_subset_Ioc_left (div_le_div_of_nonneg_left r_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2))
  have hUnion_alt : Ioo (0 : ℝ) r ⊆ ⋃ n : ℕ, s n := by
    intro x hx
    simp only [mem_iUnion, s, mem_Ioc]
    obtain ⟨n, hn⟩ := exists_nat_gt (r / x)
    refine ⟨n, ?_, hx.2.le⟩
    rw [div_lt_iff₀ (by positivity)]
    have hrx : r < (n : ℝ) * x := (div_lt_iff₀ hx.1).mp hn
    nlinarith [hx.1]
  have hbound : ∀ n : ℕ, ∫⁻ x in s n, F x ≤ ENNReal.ofReal (1 / Real.log (1 / r)) := by
    intro n
    let a : ℝ := r / (n + 2 : ℝ)
    have ha_pos : 0 < a := div_pos r_pos (by positivity)
    have har : a < r := by
      dsimp [a]; rw [div_lt_iff₀ (by positivity)]; nlinarith [r_pos]
    have hderiv : ∀ x ∈ uIcc a r,
        HasDerivAt (fun t => 1 / Real.log (1 / t)) (1 / (x * (Real.log (1 / x)) ^ 2)) x := by
      intro x hx
      rw [uIcc_of_le har.le] at hx
      have hx_pos : 0 < x := ha_pos.trans_le hx.1
      have h1x : 1 < 1 / x := (one_lt_div hx_pos).mpr (hx.2.trans_lt r_lt_one)
      have hlx : Real.log (1 / x) ≠ 0 := (Real.log_pos h1x).ne'
      have hd1 : HasDerivAt (fun t => Real.log (1 / t)) (-1 / x) x := by
        have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx_pos.ne'
        have hlog : HasDerivAt (fun t : ℝ => Real.log t⁻¹) ((-(x ^ 2)⁻¹) / x⁻¹) x :=
          hinv.log (inv_ne_zero hx_pos.ne')
        convert hlog using 1
        · ext t; rw [one_div]
        · field_simp [hx_pos.ne']
      have hd2 := hd1.inv hlx
      have hfn : (fun t => Real.log (1 / t))⁻¹ = fun t => 1 / Real.log (1 / t) := by
        ext t; simp [one_div]
      have hval : -(-1 / x) / Real.log (1 / x) ^ 2 = 1 / (x * Real.log (1 / x) ^ 2) := by
        field_simp [hx_pos.ne', hlx]
      rw [hfn, hval] at hd2
      exact hd2
    have hcont : ContinuousOn (fun x => 1 / (x * (Real.log (1 / x)) ^ 2)) (uIcc a r) := by
      rw [uIcc_of_le har.le]
      refine continuousOn_const.div (continuousOn_id.mul ?_) ?_
      · refine (Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id ?_) ?_).pow 2
        · intro x hx; exact (ha_pos.trans_le hx.1).ne'
        · intro x hx; exact div_ne_zero one_ne_zero (ha_pos.trans_le hx.1).ne'
      · intro x hx
        have hx_pos : 0 < x := ha_pos.trans_le hx.1
        have h1x : 1 < 1 / x := (one_lt_div hx_pos).mpr (hx.2.trans_lt r_lt_one)
        exact mul_ne_zero hx_pos.ne' (pow_ne_zero 2 (Real.log_pos h1x).ne')
    have hint : IntervalIntegrable (fun x => 1 / (x * (Real.log (1 / x)) ^ 2)) volume a r :=
      hcont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le har.le] at hftc
    have hle_val : 1 / Real.log (1 / r) - 1 / Real.log (1 / a) ≤ 1 / Real.log (1 / r) := by
      have h1a : 1 < 1 / a := (one_lt_div ha_pos).mpr (har.trans r_lt_one)
      have hla : 0 < Real.log (1 / a) := Real.log_pos h1a
      linarith [div_pos one_pos hla]
    dsimp [s, F]
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        have : 0 < x := ha_pos.trans hx.1
        positivity)]
    rw [hftc]
    exact ENNReal.ofReal_le_ofReal hle_val
  have hFm : Measurable F :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_id.mul
        ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const 2)))
  have hsup : (⋃ n : ℕ, s n).indicator F = ⨆ n : ℕ, (s n).indicator F := by
    ext x
    rw [iSup_apply]
    by_cases hx : x ∈ ⋃ n : ℕ, s n
    · rw [indicator_of_mem hx]
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      refine le_antisymm ?_ (iSup_le fun m => indicator_le_self _ _ x)
      exact le_iSup_of_le n (by rw [indicator_of_mem hn])
    · rw [indicator_of_notMem hx]
      refine le_antisymm zero_le' (iSup_le fun n => ?_)
      rw [indicator_of_notMem (fun hn => hx (mem_iUnion.mpr ⟨n, hn⟩))]
  calc ∫⁻ x in Ioo (0 : ℝ) r, F x
      ≤ ∫⁻ x in ⋃ n : ℕ, s n, F x := lintegral_mono_set hUnion_alt
    _ = ⨆ n : ℕ, ∫⁻ x in s n, F x := by
        rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc), hsup]
        simp_rw [iSup_apply]
        rw [lintegral_iSup (fun n => hFm.indicator measurableSet_Ioc)
            (fun m n hmn => Set.indicator_le_indicator_of_subset (hs_mono hmn) (fun _ => zero_le'))]
        simp_rw [lintegral_indicator measurableSet_Ioc]
        rfl
    _ ≤ ENNReal.ofReal (1 / Real.log (1 / r)) := iSup_le hbound
    _ < ⊤ := ENNReal.ofReal_lt_top

noncomputable def H12 (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2) ∂(volume.prod volume)

lemma H12_eq_iterated (u : ℝ → ℝ) (hu : Measurable u) :
    H12 u = ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2 / (x - y) ^ 2) := by
  unfold H12
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  exact lintegral_prod _ hm.aemeasurable

lemma H12_add {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (h1 : H12 u < ⊤) (h2 : H12 v < ⊤) : H12 (fun x => u x + v x) < ⊤ := by
  unfold H12 at *
  have hle : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (((u p.1 + v p.1) - (u p.2 + v p.2)) ^ 2 / (p.1 - p.2) ^ 2) ≤
        2 * ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2) +
        2 * ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / (p.1 - p.2) ^ 2) := by
    intro p
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ((u p.1 + v p.1) - (u p.2 + v p.2)) ^ 2 ≤
        2 * (u p.1 - u p.2) ^ 2 + 2 * (v p.1 - v p.2) ^ 2 := by
      nlinarith [sq_nonneg ((u p.1 - u p.2) - (v p.1 - v p.2))]
    calc ((u p.1 + v p.1) - (u p.2 + v p.2)) ^ 2 / (p.1 - p.2) ^ 2
        ≤ (2 * (u p.1 - u p.2) ^ 2 + 2 * (v p.1 - v p.2) ^ 2) / (p.1 - p.2) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 2 * ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2) +
          2 * ((v p.1 - v p.2) ^ 2 / (p.1 - p.2) ^ 2) := by ring
  have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / (p.1 - p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((((hv.comp measurable_fst).sub (hv.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((u p.1 + v p.1) - (u p.2 + v p.2)) ^ 2 / (p.1 - p.2) ^ 2)
        ∂(volume.prod volume)
      ≤ ∫⁻ p : ℝ × ℝ, (2 * ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2) +
          2 * ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / (p.1 - p.2) ^ 2)) ∂(volume.prod volume) :=
        lintegral_mono hle
    _ = 2 * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2) ∂(volume.prod volume) +
        2 * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / (p.1 - p.2) ^ 2) ∂(volume.prod volume) := by
        rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul 2 hm1, lintegral_const_mul 2 hm2]
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) h1, ENNReal.mul_lt_top (by norm_num) h2⟩

lemma H12_h_lt_top : H12 h < ⊤ := by
  unfold H12
  let K : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((h p.1 - h p.2) ^ 2 / (p.1 - p.2) ^ 2)
  have hKm : Measurable K :=
    ENNReal.measurable_ofReal.comp
      ((((h_measurable.comp measurable_fst).sub (h_measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  let A : Set (ℝ × ℝ) := Icc 1 5 ×ˢ Icc 1 5
  let B1 : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 2 4 ∧ 1 < |p.1 - p.2|}
  let B2 : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 2 4 ∧ 1 < |p.1 - p.2|}
  have hA : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hB1 : MeasurableSet B1 :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).abs)
  have hB2 : MeasurableSet B2 :=
    (measurableSet_Icc.preimage measurable_snd).inter
      (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).abs)
  have hcover : ∀ p : ℝ × ℝ, K p ≠ 0 → p ∈ A ∪ B1 ∪ B2 := by
    intro p hp
    have hne : h p.1 ≠ h p.2 := by
      intro heq; apply hp; simp [K, heq]
    have hmem : p.1 ∈ Icc 2 4 ∨ p.2 ∈ Icc 2 4 := by
      by_contra hnot; push_neg at hnot
      exact hne (by rw [h_eq_zero_of_not_mem hnot.1, h_eq_zero_of_not_mem hnot.2])
    rcases le_or_gt |p.1 - p.2| 1 with hdist | hdist
    · left; left
      rcases hmem with h1 | h2
      · refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
        have := abs_le.mp hdist
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · refine ⟨?_, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
        have := abs_le.mp hdist
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rcases hmem with h1 | h2
      · exact Or.inl (Or.inr ⟨h1, hdist⟩)
      · exact Or.inr ⟨h2, hdist⟩
  have hle_ind : ∀ p, K p ≤ A.indicator K p + B1.indicator K p + B2.indicator K p := by
    intro p
    by_cases hp : K p = 0
    · rw [hp]; exact zero_le'
    · rcases hcover p hp with (hA' | hB1') | hB2'
      · rw [indicator_of_mem hA']; exact le_add_right (le_add_right le_rfl)
      · rw [indicator_of_mem hB1']; exact le_add_right (le_add_left le_rfl)
      · rw [indicator_of_mem hB2']; exact le_add_left le_rfl
  have hle_sum : ∫⁻ p, K p ∂(volume.prod volume) ≤
      (∫⁻ p in A, K p ∂(volume.prod volume)) +
      (∫⁻ p in B1, K p ∂(volume.prod volume)) +
      (∫⁻ p in B2, K p ∂(volume.prod volume)) := by
    calc ∫⁻ p, K p ∂(volume.prod volume)
        ≤ ∫⁻ p, (A.indicator K p + B1.indicator K p + B2.indicator K p) ∂(volume.prod volume) :=
          lintegral_mono hle_ind
      _ = (∫⁻ p, A.indicator K p ∂(volume.prod volume)) +
          (∫⁻ p, B1.indicator K p ∂(volume.prod volume)) +
          (∫⁻ p, B2.indicator K p ∂(volume.prod volume)) := by
          have hAB1 : Measurable (fun p => A.indicator K p + B1.indicator K p) :=
            (hKm.indicator hA).add (hKm.indicator hB1)
          rw [lintegral_add_left hAB1, lintegral_add_left (hKm.indicator hA)]
      _ = _ := by
          rw [lintegral_indicator hA, lintegral_indicator hB1, lintegral_indicator hB2]
  have hB1_lt : ∫⁻ p in B1, K p ∂(volume.prod volume) < ⊤ := by
    have hKB1 : ∫⁻ p in B1, K p ∂(volume.prod volume) ≤
        ∫⁻ x in Icc (2 : ℝ) 4, ∫⁻ y in {y : ℝ | 1 < |x - y|}, ENNReal.ofReal (1 / (x - y) ^ 2) := by
      rw [← lintegral_indicator hB1, lintegral_prod _ (hKm.indicator hB1).aemeasurable,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Icc (2 : ℝ) 4
      · have hmy : MeasurableSet {y : ℝ | 1 < |x - y|} :=
          measurableSet_lt measurable_const (measurable_const.sub measurable_id).abs
        rw [indicator_of_mem hx, ← lintegral_indicator hmy]
        refine lintegral_mono fun y => ?_
        by_cases hxy : 1 < |x - y|
        · rw [indicator_of_mem (show (x, y) ∈ B1 from ⟨hx, hxy⟩),
            indicator_of_mem (show y ∈ {y : ℝ | 1 < |x - y|} from hxy)]
          apply ENNReal.ofReal_le_ofReal
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have habs : |h x - h y| ≤ 1 := by
            calc |h x - h y| ≤ |h x| + |h y| := abs_sub _ _
              _ ≤ 1 / 4 + 1 / 4 := add_le_add (h_abs_le x) (h_abs_le y)
              _ ≤ 1 := by norm_num
          nlinarith [sq_abs (h x - h y), abs_nonneg (h x - h y)]
        · rw [indicator_of_notMem (show (x, y) ∉ B1 from fun hm => hxy hm.2),
            indicator_of_notMem (show y ∉ {y : ℝ | 1 < |x - y|} from hxy)]
      · rw [indicator_of_notMem hx]
        have hzero : ∀ y, B1.indicator K (x, y) = 0 := fun y =>
          indicator_of_notMem (fun hm => hx hm.1) _
        simp [hzero]
    have hinner : ∀ x : ℝ, ∫⁻ y in {y : ℝ | 1 < |x - y|}, ENNReal.ofReal (1 / (x - y) ^ 2) ≤
        ENNReal.ofReal 2 := fun x => by
      have hset : {y : ℝ | 1 < |x - y|} = Iio (x - 1) ∪ Ioi (x + 1) := by
        ext y; simp only [mem_setOf_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · rintro (h1 | h2)
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
      rw [hset]
      refine le_trans (lintegral_union_le _ _ _) ?_
      have hi1 : ∫⁻ y in Iio (x - 1), ENNReal.ofReal (1 / (x - y) ^ 2) = ENNReal.ofReal 1 := by
        rw [← lintegral_indicator measurableSet_Iio]
        have hsub := lintegral_sub_left_eq_self (μ := volume)
          (fun y => (Iio (x - 1)).indicator (fun z => ENNReal.ofReal (1 / (x - z) ^ 2)) y) x
        rw [← hsub]
        have heq : (fun u => (Iio (x - 1)).indicator (fun z => ENNReal.ofReal (1 / (x - z) ^ 2)) (x - u)) =
            (Ioi (1 : ℝ)).indicator (fun u => ENNReal.ofReal (1 / u ^ 2)) := by
          ext u
          by_cases hu : 1 < u
          · rw [indicator_of_mem (show x - u ∈ Iio (x - 1) by simp; linarith),
              indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu)]
            congr 2; ring
          · rw [indicator_of_notMem (show x - u ∉ Iio (x - 1) by simp; linarith),
              indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from hu)]
        rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_inv_sq 1 zero_lt_one, div_one]
      have hi2 : ∫⁻ y in Ioi (x + 1), ENNReal.ofReal (1 / (x - y) ^ 2) = ENNReal.ofReal 1 := by
        rw [← lintegral_indicator measurableSet_Ioi]
        have hadd := lintegral_add_left_eq_self (μ := volume)
          (fun y => (Ioi (x + 1)).indicator (fun z => ENNReal.ofReal (1 / (x - z) ^ 2)) y) x
        rw [← hadd]
        have heq : (fun u => (Ioi (x + 1)).indicator (fun z => ENNReal.ofReal (1 / (x - z) ^ 2)) (x + u)) =
            (Ioi (1 : ℝ)).indicator (fun u => ENNReal.ofReal (1 / u ^ 2)) := by
          ext u
          by_cases hu : 1 < u
          · rw [indicator_of_mem (show x + u ∈ Ioi (x + 1) by simp; linarith),
              indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu)]
            congr 2; ring
          · rw [indicator_of_notMem (show x + u ∉ Ioi (x + 1) by simp; linarith),
              indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from hu)]
        rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_inv_sq 1 zero_lt_one, div_one]
      rw [hi1, hi2, ← ENNReal.ofReal_add zero_le_one zero_le_one]
      norm_num
    calc ∫⁻ p in B1, K p ∂(volume.prod volume)
        ≤ ∫⁻ _ in Icc (2 : ℝ) 4, ENNReal.ofReal 2 :=
          hKB1.trans (lintegral_mono hinner)
      _ = ENNReal.ofReal 2 * volume (Icc (2 : ℝ) 4) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  refine lt_of_le_of_lt hle_sum (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, hB1_lt⟩, ?_⟩)
  · have hKA : ∀ p, K p ≤ ENNReal.ofReal 1 := fun p => by
      apply ENNReal.ofReal_le_ofReal
      by_cases heq : p.1 = p.2
      · simp [heq]
      · have hpos : 0 < (p.1 - p.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
        rw [div_le_one hpos]
        have hl := h_lipschitz p.1 p.2
        have hsq : |h p.1 - h p.2| ^ 2 ≤ |p.1 - p.2| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (h p.1 - h p.2), abs_nonneg (p.1 - p.2)]) hl
        simpa [sq_abs] using hsq
    calc ∫⁻ p in A, K p ∂(volume.prod volume)
        ≤ ∫⁻ _ in A, ENNReal.ofReal 1 ∂(volume.prod volume) := lintegral_mono hKA
      _ = ENNReal.ofReal 1 * (volume.prod volume) A := setLIntegral_const _ _
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  · have hswap : ∫⁻ p in B2, K p ∂(volume.prod volume) = ∫⁻ p in B1, K p ∂(volume.prod volume) := by
      rw [← lintegral_indicator hB2, ← lintegral_indicator hB1,
        lintegral_prod _ (hKm.indicator hB2).aemeasurable,
        lintegral_prod _ (hKm.indicator hB1).aemeasurable,
        lintegral_lintegral_swap (f := fun x y => B2.indicator K (x, y)) (hKm.indicator hB2).aemeasurable]
      congr 1; ext x; congr 1; ext y
      have hmem : (y, x) ∈ B2 ↔ (x, y) ∈ B1 := by
        simp [B1, B2, abs_sub_comm]
      by_cases hp : (x, y) ∈ B1
      · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp]
        dsimp [K]; congr 1; ring
      · rw [indicator_of_notMem (fun hm => hp (hmem.mp hm)), indicator_of_notMem hp]
    rw [hswap]
    exact hB1_lt

lemma H12_f_pos_lt_top :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) x,
      ENNReal.ofReal ((f x - f y) ^ 2 / (x - y) ^ 2) < ⊤ := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y => ENNReal.ofReal ((f x - f y) ^ 2 / (x - y) ^ 2)
  have hKm : Measurable (Function.uncurry K) :=
    ENNReal.measurable_ofReal.comp
      ((((f_measurable.comp measurable_fst).sub (f_measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi r_pos.le).symm
  rw [hsplit]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · -- Region 0 < y < x ≤ r
    let C : ℝ≥0∞ := ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2)
    have hC : C < ⊤ := lintegral_Ioo_log_div_sq_lt_top
    have hinner : ∀ x ∈ Ioc (0 : ℝ) r,
        ∫⁻ y in Ioo (0 : ℝ) x, K x y ≤
          ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2)) * C := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have h1x : 1 < 1 / x := (one_lt_div hx0).mpr (hx.2.trans_lt r_lt_one)
      have hlx : 0 < Real.log (1 / x) := Real.log_pos h1x
      have hbound : ∀ y ∈ Ioo (0 : ℝ) x,
          K x y ≤ ENNReal.ofReal (1 / (Real.log (1 / x)) ^ 2) *
            ENNReal.ofReal ((Real.log (x / y)) ^ 2 / (x - y) ^ 2) := by
        intro y hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hd := f_diff_bound hy.1 hy.2.le hx.2
        have hsq : (f x - f y) ^ 2 ≤ (Real.log (x / y) / Real.log (1 / x)) ^ 2 := by
          have h1 : |f x - f y| ≤ Real.log (x / y) / Real.log (1 / x) := by
            have hnonneg : 0 ≤ Real.log (x / y) / Real.log (1 / x) :=
              div_nonneg (Real.log_nonneg ((one_le_div hy.1).mpr hy.2.le)) hlx.le
            linarith
          simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f x - f y)]) h1
        calc (f x - f y) ^ 2 / (x - y) ^ 2
            ≤ (Real.log (x / y) / Real.log (1 / x)) ^ 2 / (x - y) ^ 2 :=
              div_le_div_of_nonneg_right hsq (sq_nonneg _)
          _ = 1 / (Real.log (1 / x)) ^ 2 * ((Real.log (x / y)) ^ 2 / (x - y) ^ 2) := by ring
      calc ∫⁻ y in Ioo (0 : ℝ) x, K x y
          ≤ ∫⁻ y in Ioo (0 : ℝ) x, ENNReal.ofReal (1 / (Real.log (1 / x)) ^ 2) *
              ENNReal.ofReal ((Real.log (x / y)) ^ 2 / (x - y) ^ 2) :=
            setLIntegral_mono' measurableSet_Ioo hbound
        _ = ENNReal.ofReal (1 / (Real.log (1 / x)) ^ 2) *
              ∫⁻ y in Ioo (0 : ℝ) x, ENNReal.ofReal ((Real.log (x / y)) ^ 2 / (x - y) ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2)) * C := by
            have hscale : ∫⁻ y in Ioo (0 : ℝ) x, ENNReal.ofReal ((Real.log (x / y)) ^ 2 / (x - y) ^ 2) =
                ENNReal.ofReal (1 / x) * C := by
              let F : ℝ → ℝ≥0∞ :=
                (Ioo (0 : ℝ) x).indicator (fun y => ENNReal.ofReal ((Real.log (x / y)) ^ 2 / (x - y) ^ 2))
              have hFm : Measurable F :=
                (ENNReal.measurable_ofReal.comp
                  (((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const 2).div
                    ((measurable_const.sub measurable_id).pow_const 2))).indicator measurableSet_Ioo
              have hsc := lintegral_comp_mul_left x hx0 F hFm
              rw [← lintegral_indicator measurableSet_Ioo]
              have hFcomp : ∀ u, F (x * u) = ENNReal.ofReal (1 / x ^ 2) *
                  (Ioo (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2)) u := by
                intro u
                dsimp [F]
                by_cases hu : u ∈ Ioo (0 : ℝ) 1
                · have hxu : x * u ∈ Ioo (0 : ℝ) x := ⟨mul_pos hx0 hu.1, by nlinarith [hu.2]⟩
                  rw [indicator_of_mem hxu, indicator_of_mem hu, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have hdiv : x / (x * u) = 1 / u := by field_simp [hx0.ne', hu.1.ne']
                  rw [hdiv]; field_simp [hx0.ne']
                · have hxu : x * u ∉ Ioo (0 : ℝ) x := fun hm => hu
                    ⟨pos_of_mul_pos_right hm.1 hx0.le, (mul_lt_iff_lt_one_right hx0).mp hm.2⟩
                  rw [indicator_of_notMem hxu, indicator_of_notMem hu, mul_zero]
              simp_rw [hFcomp] at hsc
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_indicator measurableSet_Ioo] at hsc
              have hmul : ENNReal.ofReal x * (ENNReal.ofReal x⁻¹ * ∫⁻ y, F y) = ∫⁻ y, F y := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hx0.le, mul_inv_cancel₀ hx0.ne',
                  ENNReal.ofReal_one, one_mul]
              rw [← hmul, ← hsc, ← mul_assoc, ← ENNReal.ofReal_mul hx0.le]
              congr 2; field_simp [hx0.ne']
            rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hIoc_eq : ∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2)) =
        ∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2)) :=
      setLIntegral_congr Ioo_ae_eq_Ioc.symm
    calc ∫⁻ x in Ioc (0 : ℝ) r, ∫⁻ y in Ioo (0 : ℝ) x, K x y
        ≤ ∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2)) * C :=
          setLIntegral_mono' measurableSet_Ioc hinner
      _ = (∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2))) * C :=
          lintegral_mul_const' C _ hC.ne
      _ = (∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (1 / (x * (Real.log (1 / x)) ^ 2))) * C := by
          rw [hIoc_eq]
      _ < ⊤ := ENNReal.mul_lt_top lintegral_Ioo_inv_mul_log_sq_lt_top hC
  · -- Region 0 < y < r < x (since for r ≤ y < x, f x = f y = 0)
    have hinner_eq : ∀ x ∈ Ioi r,
        ∫⁻ y in Ioo (0 : ℝ) x, K x y = ∫⁻ y in Ioo (0 : ℝ) r, K x y := by
      intro x hx
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : y ∈ Ioo (0 : ℝ) r
      · rw [indicator_of_mem (show y ∈ Ioo 0 x from ⟨hy.1, hy.2.trans hx⟩), indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        by_cases hyx : y ∈ Ioo (0 : ℝ) x
        · rw [indicator_of_mem hyx]
          have hfx : f x = 0 := f_eq_zero_of_gt (by rw [abs_of_pos (r_pos.trans hx)]; exact hx)
          have hfy : f y = 0 := by
            have hry : r ≤ y := by
              by_contra hlt; exact hy ⟨hyx.1, not_le.mp hlt⟩
            rcases eq_or_lt_of_le hry with rfl | hlt
            · exact f_r
            · exact f_eq_zero_of_gt (by rw [abs_of_pos hyx.1]; exact hlt)
          simp [K, hfx, hfy]
        · rw [indicator_of_notMem hyx]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_eq]
    rw [lintegral_lintegral_swap hKm.aemeasurable]
    let C : ℝ≥0∞ := ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2)
    have hbound_y : ∀ y ∈ Ioo (0 : ℝ) r,
        ∫⁻ x in Ioi r, K x y ≤
          ENNReal.ofReal (r / (Real.log (1 / r)) ^ 2) *
            ENNReal.ofReal ((Real.log (r / y)) ^ 2 / (r - y) ^ 2) := by
      intro y hy
      have hfx : ∀ x ∈ Ioi r, K x y = ENNReal.ofReal ((f r - f y) ^ 2) * ENNReal.ofReal (1 / (x - y) ^ 2) := by
        intro x hx
        have hfx0 : f x = 0 := f_eq_zero_of_gt (by rw [abs_of_pos (r_pos.trans hx)]; exact hx)
        dsimp [K]
        rw [hfx0, f_r, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfx,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have htail : ∫⁻ x in Ioi r, ENNReal.ofReal (1 / (x - y) ^ 2) = ENNReal.ofReal (1 / (r - y)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        have hadd := lintegral_add_right_eq_self (μ := volume)
          (fun x => (Ioi r).indicator (fun z => ENNReal.ofReal (1 / (z - y) ^ 2)) x) y
        rw [← hadd]
        have heq : (fun u => (Ioi r).indicator (fun z => ENNReal.ofReal (1 / (z - y) ^ 2)) (u + y)) =
            (Ioi (r - y)).indicator (fun u => ENNReal.ofReal (1 / u ^ 2)) := by
          ext u
          by_cases hu : r - y < u
          · rw [indicator_of_mem (show u + y ∈ Ioi r by simp; linarith), indicator_of_mem (show u ∈ Ioi (r - y) from hu)]
            congr 2; ring
          · rw [indicator_of_notMem (show u + y ∉ Ioi r by simp; linarith), indicator_of_notMem (show u ∉ Ioi (r - y) from hu)]
        rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_inv_sq (r - y) (sub_pos.mpr hy.2)]
      rw [htail, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (div_nonneg r_pos.le (sq_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hd := f_diff_bound hy.1 hy.2.le le_rfl
      have hlr : 0 < Real.log (1 / r) := by rw [log_one_div_r]; exact Real.exp_pos _
      have hsq : (f r - f y) ^ 2 ≤ (Real.log (r / y) / Real.log (1 / r)) ^ 2 := by
        have hnonneg : 0 ≤ Real.log (r / y) / Real.log (1 / r) :=
          div_nonneg (Real.log_nonneg ((one_le_div hy.1).mpr hy.2.le)) hlr.le
        have h1 : |f r - f y| ≤ Real.log (r / y) / Real.log (1 / r) := by linarith
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f r - f y)]) h1
      have hry_pos : 0 < r - y := sub_pos.mpr hy.2
      calc (f r - f y) ^ 2 * (1 / (r - y))
          ≤ (Real.log (r / y) / Real.log (1 / r)) ^ 2 * (1 / (r - y)) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (r - y) / (Real.log (1 / r)) ^ 2 * ((Real.log (r / y)) ^ 2 / (r - y) ^ 2) := by
            field_simp [hry_pos.ne', hlr.ne']
        _ ≤ r / (Real.log (1 / r)) ^ 2 * ((Real.log (r / y)) ^ 2 / (r - y) ^ 2) := by
            gcongr; linarith [hy.1]
    have hscale : ∫⁻ y in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.log (r / y)) ^ 2 / (r - y) ^ 2) =
        ENNReal.ofReal (1 / r) * C := by
      let F : ℝ → ℝ≥0∞ :=
        (Ioo (0 : ℝ) r).indicator (fun y => ENNReal.ofReal ((Real.log (r / y)) ^ 2 / (r - y) ^ 2))
      have hFm : Measurable F :=
        (ENNReal.measurable_ofReal.comp
          (((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const 2).div
            ((measurable_const.sub measurable_id).pow_const 2))).indicator measurableSet_Ioo
      have hsc := lintegral_comp_mul_left r r_pos F hFm
      rw [← lintegral_indicator measurableSet_Ioo]
      have hFcomp : ∀ u, F (r * u) = ENNReal.ofReal (1 / r ^ 2) *
          (Ioo (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal ((Real.log (1 / u)) ^ 2 / (1 - u) ^ 2)) u := by
        intro u
        dsimp [F]
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · have hru : r * u ∈ Ioo (0 : ℝ) r := ⟨mul_pos r_pos hu.1, by nlinarith [hu.2, r_pos]⟩
          rw [indicator_of_mem hru, indicator_of_mem hu, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hdiv : r / (r * u) = 1 / u := by field_simp [r_pos.ne', hu.1.ne']
          rw [hdiv]; field_simp [r_pos.ne']
        · have hru : r * u ∉ Ioo (0 : ℝ) r := fun hm => hu
            ⟨pos_of_mul_pos_right hm.1 r_pos.le, (mul_lt_iff_lt_one_right r_pos).mp hm.2⟩
          rw [indicator_of_notMem hru, indicator_of_notMem hu, mul_zero]
      simp_rw [hFcomp] at hsc
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_Ioo] at hsc
      have hmul : ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * ∫⁻ y, F y) = ∫⁻ y, F y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul r_pos.le, mul_inv_cancel₀ r_pos.ne',
          ENNReal.ofReal_one, one_mul]
      rw [← hmul, ← hsc, ← mul_assoc, ← ENNReal.ofReal_mul r_pos.le]
      congr 2; field_simp [r_pos.ne']
    calc ∫⁻ y in Ioo (0 : ℝ) r, ∫⁻ x in Ioi r, K x y
        ≤ ∫⁻ y in Ioo (0 : ℝ) r, ENNReal.ofReal (r / (Real.log (1 / r)) ^ 2) *
            ENNReal.ofReal ((Real.log (r / y)) ^ 2 / (r - y) ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo hbound_y
      _ = ENNReal.ofReal (r / (Real.log (1 / r)) ^ 2) *
            ∫⁻ y in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.log (r / y)) ^ 2 / (r - y) ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (r / (Real.log (1 / r)) ^ 2) * (ENNReal.ofReal (1 / r) * C) := by
          rw [hscale]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_Ioo_log_div_sq_lt_top)

lemma H12_f_lt_top : H12 f < ⊤ := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y => ENNReal.ofReal ((f x - f y) ^ 2 / (x - y) ^ 2)
  have hKm : Measurable (Function.uncurry K) :=
    ENNReal.measurable_ofReal.comp
      ((((f_measurable.comp measurable_fst).sub (f_measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  have hK_symm : ∀ x y, K x y = K y x := fun x y => by dsimp [K]; congr 1; ring
  have hpos_quad : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K x y < ⊤ := by
    have hsplit_y : ∀ x ∈ Ioi (0 : ℝ),
        ∫⁻ y in Ioi (0 : ℝ), K x y =
          (∫⁻ y in Ioo (0 : ℝ) x, K x y) + (∫⁻ y in Ioi x, K x y) := by
      intro x hx
      have h1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx.le).symm
      rw [h1, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
        setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsplit_y]
    have hm1 : Measurable (fun x => ∫⁻ y in Ioo (0 : ℝ) x, K x y) := by
      have : (fun x => ∫⁻ y in Ioo (0 : ℝ) x, K x y) =
          fun x => ∫⁻ y, ({p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1}).indicator (Function.uncurry K) (x, y) := by
        ext x
        rw [← lintegral_indicator measurableSet_Ioo]; congr 1
      rw [this]
      exact Measurable.lintegral_prod_right' (hKm.indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)))
    rw [lintegral_add_left hm1]
    have hswap : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi x, K x y =
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) x, K x y := by
      have hrewrite1 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi x, K x y =
          ∫⁻ x, ∫⁻ y, ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}).indicator (Function.uncurry K) (x, y) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1; ext x
        by_cases hx : 0 < x
        · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), ← lintegral_indicator measurableSet_Ioi]
          congr 1; ext y
          by_cases hxy : x < y
          · rw [indicator_of_mem (show y ∈ Ioi x from hxy),
              indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} from ⟨hx, hxy⟩)]; rfl
          · rw [indicator_of_notMem (show y ∉ Ioi x from hxy),
              indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} from fun hm => hxy hm.2)]
        · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx)]
          symm
          have h0 : ∀ y, ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}).indicator (Function.uncurry K) (x, y) = 0 :=
            fun y => indicator_of_notMem (fun hm => hx hm.1) _
          simp [h0]
      have hrewrite2 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) x, K x y =
          ∫⁻ y, ∫⁻ x, ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}).indicator (Function.uncurry K) (x, y) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1; ext y
        by_cases hy : 0 < y
        · rw [indicator_of_mem (show y ∈ Ioi 0 from hy), ← lintegral_indicator measurableSet_Ioo]
          congr 1; ext x
          by_cases hx : x ∈ Ioo 0 y
          · rw [indicator_of_mem hx,
              indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} from hx)]
            exact hK_symm y x
          · rw [indicator_of_notMem hx,
              indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} from hx)]
        · rw [indicator_of_notMem (show y ∉ Ioi 0 from hy)]
          symm
          have h0 : ∀ x, ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}).indicator (Function.uncurry K) (x, y) = 0 :=
            fun x => indicator_of_notMem (fun hm => hy (hm.1.trans hm.2)) _
          simp [h0]
      rw [hrewrite1, hrewrite2]
      exact lintegral_lintegral_swap
        (f := fun x y => ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}).indicator (Function.uncurry K) (x, y))
        (hKm.indicator
          ((measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_snd))).aemeasurable
    rw [hswap]
    exact ENNReal.add_lt_top.mpr ⟨H12_f_pos_lt_top, H12_f_pos_lt_top⟩
  -- Split ℝ × ℝ into 4 quadrants
  rw [H12_eq_iterated f f_measurable]
  change ∫⁻ x, ∫⁻ y, K x y < ⊤
  have hsplit_R : ∀ (F : ℝ → ℝ≥0∞),
      ∫⁻ x, F x = (∫⁻ x in Ioi (0 : ℝ), F x) + (∫⁻ x in Iio (0 : ℝ), F x) := fun F => by
    have hunion : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ)ᶜ = {0} := by
        ext x; simp [not_or, le_antisymm_iff]
      rw [ae_eq_univ, this]; simp
    rw [← setLIntegral_univ, ← setLIntegral_congr hunion,
      lintegral_union measurableSet_Iio (by rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; linarith [mem_Ioi.mp h1, mem_Iio.mp h2])]
  have hneg_eq : ∀ (F : ℝ → ℝ≥0∞), ∫⁻ x in Iio (0 : ℝ), F x = ∫⁻ x in Ioi (0 : ℝ), F (-x) := fun F => by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self]
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show -x ∈ Iio 0 by simp; linarith), indicator_of_mem (show x ∈ Ioi 0 from hx)]
    · rw [indicator_of_notMem (show -x ∉ Iio 0 by simp; linarith), indicator_of_notMem (show x ∉ Ioi 0 from hx)]
  have hcross : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), K x (-y) ≤ K x y := by
    intro x hx y hy
    dsimp [K]
    rw [f_even]
    apply ENNReal.ofReal_le_ofReal
    by_cases hxy : x = y
    · subst hxy; simp
    · apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
  rw [hsplit_R, hneg_eq]
  have hpart1 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K x y ≤ 2 * ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K x y := by
    have h1 : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ y, K x y ≤ 2 * ∫⁻ y in Ioi (0 : ℝ), K x y := by
      intro x hx
      rw [hsplit_R, hneg_eq, two_mul]
      exact add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi (hcross x hx))
    calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K x y
        ≤ ∫⁻ x in Ioi (0 : ℝ), 2 * ∫⁻ y in Ioi (0 : ℝ), K x y :=
          setLIntegral_mono' measurableSet_Ioi h1
      _ = 2 * ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K x y :=
          lintegral_const_mul' 2 _ (by norm_num)
  have hpart2 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K (-x) y = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K x y := by
    congr 1; ext x
    rw [← lintegral_neg_eq_self]
    congr 1; ext y
    dsimp [K]; rw [f_even, f_even]; congr 1; ring
  rw [hpart2]
  exact ENNReal.add_lt_top.mpr
    ⟨lt_of_le_of_lt hpart1 (ENNReal.mul_lt_top (by norm_num) hpos_quad),
     lt_of_le_of_lt hpart1 (ENNReal.mul_lt_top (by norm_num) hpos_quad)⟩

lemma H12_g_lt_top : H12 g < ⊤ :=
  H12_add f_measurable h_measurable H12_f_lt_top H12_h_lt_top

/-! ### 7. From H^(1/2) finiteness to MemLp (kernel phi) 2 and OMA.disproof -/

noncomputable def kernelG (p : ℝ × ℝ) : ℝ :=
  if p.1 = p.2 then 0
  else 1 / (p.1 - p.2) - Real.sqrt ((1 + g p.1) * (1 + g p.2)) / (phi p.1 - phi p.2)

lemma kernelG_measurable : Measurable kernelG := by
  unfold kernelG
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const ?_
  have hphi : Measurable (phi : ℝ → ℝ) := phi.continuous.measurable
  exact (measurable_const.div (measurable_fst.sub measurable_snd)).sub
    ((Real.continuous_sqrt.measurable.comp
      ((measurable_const.add (g_measurable.comp measurable_fst)).mul
        (measurable_const.add (g_measurable.comp measurable_snd)))).div
      ((hphi.comp measurable_fst).sub (hphi.comp measurable_snd)))

lemma kernel_ae_eq_kernelG :
    kernel phi =ᵐ[volume.prod volume] kernelG := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), density phi p.1 = 1 + g p.1 :=
    Measure.quasiMeasurePreserving_fst.ae density_ae_eq
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), density phi p.2 = 1 + g p.2 :=
    Measure.quasiMeasurePreserving_snd.ae density_ae_eq
  filter_upwards [h1, h2] with p hp1 hp2
  unfold kernel kernelG
  split_ifs
  · rfl
  · rw [hp1, hp2]

lemma sq_integral_le_mul_integral_sq {u : ℝ → ℝ} {y x : ℝ} (hyx : y < x)
    (hu : IntervalIntegrable u volume y x) (hu2 : IntervalIntegrable (fun t => (u t) ^ 2) volume y x) :
    (∫ t in y..x, u t) ^ 2 ≤ (x - y) * ∫ t in y..x, (u t) ^ 2 := by
  let c0 : ℝ := (∫ t in y..x, u t) / (x - y)
  have hpos : 0 < x - y := sub_pos.mpr hyx
  have h0 : 0 ≤ ∫ t in y..x, (u t - c0) ^ 2 :=
    intervalIntegral.integral_nonneg hyx.le fun t _ => sq_nonneg _
  have hexp : ∫ t in y..x, (u t - c0) ^ 2 =
      (∫ t in y..x, (u t) ^ 2) - 2 * c0 * (∫ t in y..x, u t) + c0 ^ 2 * (x - y) := by
    have hcongr : (fun t => (u t - c0) ^ 2) = fun t => (u t) ^ 2 - 2 * c0 * u t + c0 ^ 2 := by
      ext t; ring
    rw [hcongr,
      intervalIntegral.integral_add (hu2.sub (hu.const_mul (2 * c0))) intervalIntegrable_const,
      intervalIntegral.integral_sub hu2 (hu.const_mul (2 * c0)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at h0
  dsimp [c0] at h0
  have hcalc : (∫ t in y..x, (u t) ^ 2) - 2 * ((∫ t in y..x, u t) / (x - y)) * (∫ t in y..x, u t) +
      ((∫ t in y..x, u t) / (x - y)) ^ 2 * (x - y) =
      (∫ t in y..x, (u t) ^ 2) - (∫ t in y..x, u t) ^ 2 / (x - y) := by
    field_simp [hpos.ne']; ring
  rw [hcalc] at h0
  have hdiv : (∫ t in y..x, u t) ^ 2 / (x - y) ≤ ∫ t in y..x, (u t) ^ 2 := by linarith
  rw [mul_comm]
  exact (div_le_iff₀ hpos).mp hdiv

lemma kernelG_sq_bound {x y : ℝ} (hyx : y < x) :
    ENNReal.ofReal ((kernelG (x, y)) ^ 2) ≤
      2 * (∫⁻ t in Ioc y x, ENNReal.ofReal ((g t - g x) ^ 2 / (x - y) ^ 3)) +
      2 * (∫⁻ t in Ioc y x, ENNReal.ofReal ((g t - g y) ^ 2 / (x - y) ^ 3)) +
      2 * ENNReal.ofReal ((g x - g y) ^ 2 / (x - y) ^ 2) := by
  have hxy_pos : 0 < x - y := sub_pos.mpr hyx
  have hphi_lb : (3 / 4) * (x - y) ≤ phi x - phi y := phiFun_lower_bound hyx.le
  have hphi_pos : 0 < phi x - phi y := by linarith
  have hu_ge : 3 / 4 ≤ 1 + g x := by linarith [(abs_le.mp (g_abs_le x)).1]
  have hv_ge : 3 / 4 ≤ 1 + g y := by linarith [(abs_le.mp (g_abs_le y)).1]
  have hker : kernelG (x, y) =
      ((phi x - phi y) / (x - y) - Real.sqrt ((1 + g x) * (1 + g y))) / (phi x - phi y) := by
    unfold kernelG
    rw [if_neg hyx.ne']
    field_simp [hxy_pos.ne', hphi_pos.ne']
  have hnum_split :
      (phi x - phi y) / (x - y) - Real.sqrt ((1 + g x) * (1 + g y)) =
        (∫ t in y..x, (g t - g x)) / (2 * (x - y)) +
        (∫ t in y..x, (g t - g y)) / (2 * (x - y)) +
        ((1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y))) := by
    have h1 : ∫ t in y..x, (g t - g x) = (∫ t in y..x, g t) - g x * (x - y) := by
      rw [intervalIntegral.integral_sub (g_intervalIntegrable y x) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ t in y..x, (g t - g y) = (∫ t in y..x, g t) - g y * (x - y) := by
      rw [intervalIntegral.integral_sub (g_intervalIntegrable y x) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [h1, h2, phi_apply, phi_apply, phiFun_sub]
    field_simp [hxy_pos.ne']; ring
  have hterm3 : |(1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y))| ≤
      |g x - g y| / 2 := by
    set u := 1 + g x
    set v := 1 + g y
    have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hsv : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
    have hsum_ge : 1 ≤ Real.sqrt u + Real.sqrt v := by
      have : (1 / 2 : ℝ) ≤ Real.sqrt u := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
        exact Real.sqrt_le_sqrt (by linarith)
      have : (1 / 2 : ℝ) ≤ Real.sqrt v := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hid : (u + v) / 2 - Real.sqrt (u * v) = (Real.sqrt u - Real.sqrt v) ^ 2 / 2 := by
      rw [Real.sqrt_mul (by linarith : 0 ≤ u)]
      have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt (by linarith)
      nlinarith
    rw [hid, abs_of_nonneg (by positivity)]
    have hdiff : u - v = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
      have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt (by linarith)
      nlinarith
    have hsq_uv : (Real.sqrt u - Real.sqrt v) ^ 2 ≤ (u - v) ^ 2 := by
      have h1 : (Real.sqrt u - Real.sqrt v) ^ 2 * 1 ≤
          (Real.sqrt u - Real.sqrt v) ^ 2 * (Real.sqrt u + Real.sqrt v) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have h2 : (u - v) ^ 2 = (Real.sqrt u - Real.sqrt v) ^ 2 * (Real.sqrt u + Real.sqrt v) ^ 2 := by
        rw [hdiff]; ring
      linarith
    have hgx_gy : |g x - g y| ≤ 1 := by
      calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (g_abs_le x) (g_abs_le y)
        _ ≤ 1 := by norm_num
    have huv_eq : u - v = g x - g y := by ring
    rw [huv_eq] at hsq_uv
    have hsq_le : (g x - g y) ^ 2 ≤ |g x - g y| := by
      nlinarith [sq_abs (g x - g y), abs_nonneg (g x - g y)]
    linarith
  have hsq_3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hcs_x : (∫ t in y..x, (g t - g x)) ^ 2 ≤ (x - y) * ∫ t in y..x, (g t - g x) ^ 2 :=
    sq_integral_le_mul_integral_sq hyx
      ((g_intervalIntegrable y x).sub intervalIntegrable_const)
      (intervalIntegrable_of_abs_le (u := fun t => (g t - g x) ^ 2)
        ((g_measurable.sub measurable_const).pow_const 2) (M := 1)
        (fun t => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have : |g t - g x| ≤ 1 := by
            calc |g t - g x| ≤ |g t| + |g x| := abs_sub _ _
              _ ≤ 1 / 4 + 1 / 4 := add_le_add (g_abs_le t) (g_abs_le x)
              _ ≤ 1 := by norm_num
          nlinarith [sq_abs (g t - g x), abs_nonneg (g t - g x)]) y x)
  have hcs_y : (∫ t in y..x, (g t - g y)) ^ 2 ≤ (x - y) * ∫ t in y..x, (g t - g y) ^ 2 :=
    sq_integral_le_mul_integral_sq hyx
      ((g_intervalIntegrable y x).sub intervalIntegrable_const)
      (intervalIntegrable_of_abs_le (u := fun t => (g t - g y) ^ 2)
        ((g_measurable.sub measurable_const).pow_const 2) (M := 1)
        (fun t => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have : |g t - g y| ≤ 1 := by
            calc |g t - g y| ≤ |g t| + |g y| := abs_sub _ _
              _ ≤ 1 / 4 + 1 / 4 := add_le_add (g_abs_le t) (g_abs_le y)
              _ ≤ 1 := by norm_num
          nlinarith [sq_abs (g t - g y), abs_nonneg (g t - g y)]) y x)
  have hreal_bound : (kernelG (x, y)) ^ 2 ≤
      2 * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y) ^ 3) +
      2 * ((∫ t in y..x, (g t - g y) ^ 2) / (x - y) ^ 3) +
      2 * ((g x - g y) ^ 2 / (x - y) ^ 2) := by
    rw [hker, div_pow, hnum_split]
    have hden : (9 / 16 : ℝ) * (x - y) ^ 2 ≤ (phi x - phi y) ^ 2 := by nlinarith
    have hnum_sq :
        ((∫ t in y..x, (g t - g x)) / (2 * (x - y)) +
         (∫ t in y..x, (g t - g y)) / (2 * (x - y)) +
         ((1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y)))) ^ 2 ≤
        (3 / 4) * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y) +
          (∫ t in y..x, (g t - g y) ^ 2) / (x - y) + (g x - g y) ^ 2) := by
      have h1 := hsq_3 ((∫ t in y..x, (g t - g x)) / (2 * (x - y)))
        ((∫ t in y..x, (g t - g y)) / (2 * (x - y)))
        ((1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y)))
      have ht3_sq : ((1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y))) ^ 2 ≤
          (g x - g y) ^ 2 / 4 := by
        have hsq := sq_le_sq' (by linarith [abs_nonneg ((1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y)))]) hterm3
        rw [sq_abs, div_pow, sq_abs] at hsq
        linarith
      have ht1_sq : ((∫ t in y..x, (g t - g x)) / (2 * (x - y))) ^ 2 ≤
          (1 / 4) * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y)) := by
        have h1 : ((∫ t in y..x, (g t - g x)) / (2 * (x - y))) ^ 2 =
            (∫ t in y..x, (g t - g x)) ^ 2 / (4 * (x - y) ^ 2) := by
          field_simp [hxy_pos.ne']; ring
        have h2 : (1 / 4) * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y)) =
            ((x - y) * ∫ t in y..x, (g t - g x) ^ 2) / (4 * (x - y) ^ 2) := by
          field_simp [hxy_pos.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hcs_x (by positivity)
      have ht2_sq : ((∫ t in y..x, (g t - g y)) / (2 * (x - y))) ^ 2 ≤
          (1 / 4) * ((∫ t in y..x, (g t - g y) ^ 2) / (x - y)) := by
        have h1 : ((∫ t in y..x, (g t - g y)) / (2 * (x - y))) ^ 2 =
            (∫ t in y..x, (g t - g y)) ^ 2 / (4 * (x - y) ^ 2) := by
          field_simp [hxy_pos.ne']; ring
        have h2 : (1 / 4) * ((∫ t in y..x, (g t - g y) ^ 2) / (x - y)) =
            ((x - y) * ∫ t in y..x, (g t - g y) ^ 2) / (4 * (x - y) ^ 2) := by
          field_simp [hxy_pos.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hcs_y (by positivity)
      linarith
    have hnonneg_rhs : 0 ≤ (∫ t in y..x, (g t - g x) ^ 2) / (x - y) +
        (∫ t in y..x, (g t - g y) ^ 2) / (x - y) + (g x - g y) ^ 2 := by
      have hix : 0 ≤ ∫ t in y..x, (g t - g x) ^ 2 :=
        intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
      have hiy : 0 ≤ ∫ t in y..x, (g t - g y) ^ 2 :=
        intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
      positivity
    calc ((∫ t in y..x, (g t - g x)) / (2 * (x - y)) +
          (∫ t in y..x, (g t - g y)) / (2 * (x - y)) +
          ((1 + g x + (1 + g y)) / 2 - Real.sqrt ((1 + g x) * (1 + g y)))) ^ 2 /
          (phi x - phi y) ^ 2
        ≤ ((3 / 4) * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y) +
            (∫ t in y..x, (g t - g y) ^ 2) / (x - y) + (g x - g y) ^ 2)) /
          ((9 / 16) * (x - y) ^ 2) := by
          exact div_le_div₀ (by positivity) hnum_sq (by positivity) hden
      _ = (4 / 3) * (((∫ t in y..x, (g t - g x) ^ 2) / (x - y) ^ 3) +
            ((∫ t in y..x, (g t - g y) ^ 2) / (x - y) ^ 3) +
            ((g x - g y) ^ 2 / (x - y) ^ 2)) := by
          field_simp [hxy_pos.ne']; ring
      _ ≤ 2 * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y) ^ 3) +
          2 * ((∫ t in y..x, (g t - g y) ^ 2) / (x - y) ^ 3) +
          2 * ((g x - g y) ^ 2 / (x - y) ^ 2) := by
          have hix : 0 ≤ ∫ t in y..x, (g t - g x) ^ 2 :=
            intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
          have hiy : 0 ≤ ∫ t in y..x, (g t - g y) ^ 2 :=
            intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
          have h1 : 0 ≤ (∫ t in y..x, (g t - g x) ^ 2) / (x - y) ^ 3 := by positivity
          have h2 : 0 ≤ (∫ t in y..x, (g t - g y) ^ 2) / (x - y) ^ 3 := by positivity
          have h3 : 0 ≤ (g x - g y) ^ 2 / (x - y) ^ 2 := by positivity
          linarith
  have hconv : ∀ z : ℝ,
      ENNReal.ofReal ((∫ t in y..x, (g t - g z) ^ 2) / (x - y) ^ 3) =
        ∫⁻ t in Ioc y x, ENNReal.ofReal ((g t - g z) ^ 2 / (x - y) ^ 3) := by
    intro z
    have hint : IntegrableOn (fun t => (g t - g z) ^ 2 / (x - y) ^ 3) (Ioc y x) volume :=
      (intervalIntegrable_of_abs_le
        (u := fun t => (g t - g z) ^ 2 / (x - y) ^ 3)
        (((g_measurable.sub measurable_const).pow_const 2).div measurable_const)
        (M := 1 / (x - y) ^ 3)
        (fun t => by
          rw [abs_of_nonneg (by positivity)]
          have : |g t - g z| ≤ 1 := by
            calc |g t - g z| ≤ |g t| + |g z| := abs_sub _ _
              _ ≤ 1 / 4 + 1 / 4 := add_le_add (g_abs_le t) (g_abs_le z)
              _ ≤ 1 := by norm_num
          exact div_le_div_of_nonneg_right
            (by nlinarith [sq_abs (g t - g z), abs_nonneg (g t - g z)]) (by positivity)) y x).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
      ← intervalIntegral.integral_of_le hyx.le, intervalIntegral.integral_div]
  calc ENNReal.ofReal ((kernelG (x, y)) ^ 2)
      ≤ ENNReal.ofReal (2 * ((∫ t in y..x, (g t - g x) ^ 2) / (x - y) ^ 3) +
          2 * ((∫ t in y..x, (g t - g y) ^ 2) / (x - y) ^ 3) +
          2 * ((g x - g y) ^ 2 / (x - y) ^ 2)) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = 2 * ENNReal.ofReal ((∫ t in y..x, (g t - g x) ^ 2) / (x - y) ^ 3) +
        2 * ENNReal.ofReal ((∫ t in y..x, (g t - g y) ^ 2) / (x - y) ^ 3) +
        2 * ENNReal.ofReal ((g x - g y) ^ 2 / (x - y) ^ 2) := by
        have hix : 0 ≤ ∫ t in y..x, (g t - g x) ^ 2 :=
          intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
        have hiy : 0 ≤ ∫ t in y..x, (g t - g y) ^ 2 :=
          intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = _ := by rw [hconv x, hconv y]

noncomputable def T1 (x y : ℝ) : ℝ≥0∞ :=
  if y < x then ∫⁻ t in Ioc y x, ENNReal.ofReal ((g t - g x) ^ 2 / (x - y) ^ 3) else 0

noncomputable def T2 (x y : ℝ) : ℝ≥0∞ :=
  if y < x then ∫⁻ t in Ioc y x, ENNReal.ofReal ((g t - g y) ^ 2 / (x - y) ^ 3) else 0

lemma T1_measurable : Measurable (Function.uncurry T1) := by
  have : Function.uncurry T1 = fun p : ℝ × ℝ =>
      ∫⁻ t, ({q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}).indicator
        (fun q => ENNReal.ofReal ((g q.2 - g q.1.1) ^ 2 / (q.1.1 - q.1.2) ^ 3)) (p, t) := by
    ext ⟨x, y⟩
    dsimp [T1]
    by_cases hyx : y < x
    · rw [if_pos hyx, ← lintegral_indicator measurableSet_Ioc]; congr 1
    · rw [if_neg hyx]
      symm
      have h0 : ∀ t, ({q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}).indicator
          (fun q => ENNReal.ofReal ((g q.2 - g q.1.1) ^ 2 / (q.1.1 - q.1.2) ^ 3)) ((x, y), t) = 0 :=
        fun t => indicator_of_notMem (fun hm => hyx (hm.1.trans_le hm.2)) _
      simp [h0]
  rw [this]
  refine Measurable.lintegral_prod_right' ?_
  refine (ENNReal.measurable_ofReal.comp
    ((((g_measurable.comp measurable_snd).sub (g_measurable.comp (measurable_fst.comp measurable_fst))).pow_const 2).div
      (((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).pow_const 3))).indicator ?_
  exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))

lemma T2_measurable : Measurable (Function.uncurry T2) := by
  have : Function.uncurry T2 = fun p : ℝ × ℝ =>
      ∫⁻ t, ({q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}).indicator
        (fun q => ENNReal.ofReal ((g q.2 - g q.1.2) ^ 2 / (q.1.1 - q.1.2) ^ 3)) (p, t) := by
    ext ⟨x, y⟩
    dsimp [T2]
    by_cases hyx : y < x
    · rw [if_pos hyx, ← lintegral_indicator measurableSet_Ioc]; congr 1
    · rw [if_neg hyx]
      symm
      have h0 : ∀ t, ({q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}).indicator
          (fun q => ENNReal.ofReal ((g q.2 - g q.1.2) ^ 2 / (q.1.1 - q.1.2) ^ 3)) ((x, y), t) = 0 :=
        fun t => indicator_of_notMem (fun hm => hyx (hm.1.trans_le hm.2)) _
      simp [h0]
  rw [this]
  refine Measurable.lintegral_prod_right' ?_
  refine (ENNReal.measurable_ofReal.comp
    ((((g_measurable.comp measurable_snd).sub (g_measurable.comp (measurable_snd.comp measurable_fst))).pow_const 2).div
      (((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).pow_const 3))).indicator ?_
  exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))

lemma T1_lt_top : ∫⁻ x, ∫⁻ y, T1 x y < ⊤ := by
  have hinner : ∀ x : ℝ, ∫⁻ y, T1 x y ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ t in Iio x, ENNReal.ofReal ((g t - g x) ^ 2 / (x - t) ^ 2) := by
    intro x
    let G : ℝ → ℝ → ℝ≥0∞ := fun y t =>
      if y < t ∧ t < x then ENNReal.ofReal ((g t - g x) ^ 2 / (x - y) ^ 3) else 0
    have hGm : Measurable (Function.uncurry G) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)
      · exact ENNReal.measurable_ofReal.comp
          ((((g_measurable.comp measurable_snd).sub measurable_const).pow_const 2).div
            ((measurable_const.sub measurable_fst).pow_const 3))
    have hT1_eq : ∀ y, T1 x y = ∫⁻ t, G y t := fun y => by
      dsimp [T1]
      by_cases hyx : y < x
      · rw [if_pos hyx, setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext t
        by_cases ht : t ∈ Ioo y x
        · rw [indicator_of_mem ht]; dsimp [G]; rw [if_pos (show y < t ∧ t < x from ht)]
        · rw [indicator_of_notMem ht]; dsimp [G]; rw [if_neg (show ¬ (y < t ∧ t < x) from ht)]
      · rw [if_neg hyx]
        symm
        have h0 : ∀ t, G y t = 0 := fun t => if_neg (fun hm => hyx (hm.1.trans hm.2))
        simp [h0]
    simp_rw [hT1_eq]
    rw [lintegral_lintegral_swap hGm.aemeasurable, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    by_cases htx : t < x
    · rw [indicator_of_mem (show t ∈ Iio x from htx)]
      have hG_t : (fun y => G y t) =
          (Iio t).indicator (fun y => ENNReal.ofReal ((g t - g x) ^ 2) * ENNReal.ofReal (1 / (x - y) ^ 3)) := by
        ext y
        by_cases hyt : y < t
        · rw [indicator_of_mem (show y ∈ Iio t from hyt)]; dsimp [G]; rw [if_pos ⟨hyt, htx⟩, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
        · rw [indicator_of_notMem (show y ∉ Iio t from hyt)]; dsimp [G]; rw [if_neg (fun hm => hyt hm.1)]
      rw [hG_t, lintegral_indicator measurableSet_Iio,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hcube : ∫⁻ y in Iio t, ENNReal.ofReal (1 / (x - y) ^ 3) =
          ENNReal.ofReal (1 / (2 * (x - t) ^ 2)) := by
        rw [← lintegral_indicator measurableSet_Iio]
        have hsub := lintegral_sub_left_eq_self (μ := volume)
          (fun y => (Iio t).indicator (fun z => ENNReal.ofReal (1 / (x - z) ^ 3)) y) x
        rw [← hsub]
        have heq : (fun u => (Iio t).indicator (fun z => ENNReal.ofReal (1 / (x - z) ^ 3)) (x - u)) =
            (Ioi (x - t)).indicator (fun u => ENNReal.ofReal (1 / u ^ 3)) := by
          ext u
          by_cases hu : x - t < u
          · rw [indicator_of_mem (show x - u ∈ Iio t by simp; linarith), indicator_of_mem (show u ∈ Ioi (x - t) from hu)]
            congr 2; ring
          · rw [indicator_of_notMem (show x - u ∉ Iio t by simp; linarith), indicator_of_notMem (show u ∉ Ioi (x - t) from hu)]
        rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_inv_cube (x - t) (sub_pos.mpr htx)]
      rw [hcube, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
      apply le_of_eq; congr 1; field_simp [(sub_pos.mpr htx).ne']
    · rw [indicator_of_notMem (show t ∉ Iio x from htx), mul_zero]
      have h0 : ∀ y, G y t = 0 := fun y => if_neg (fun hm => htx hm.2)
      simp [h0]
  calc ∫⁻ x, ∫⁻ y, T1 x y
      ≤ ∫⁻ x, ENNReal.ofReal (1 / 2) * ∫⁻ t in Iio x, ENNReal.ofReal ((g t - g x) ^ 2 / (x - t) ^ 2) :=
        lintegral_mono hinner
    _ ≤ ∫⁻ x, ENNReal.ofReal (1 / 2) * ∫⁻ t, ENNReal.ofReal ((g x - g t) ^ 2 / (x - t) ^ 2) := by
        refine lintegral_mono fun x => ?_
        have hsym : (fun t => ENNReal.ofReal ((g t - g x) ^ 2 / (x - t) ^ 2)) =
            fun t => ENNReal.ofReal ((g x - g t) ^ 2 / (x - t) ^ 2) := by
          ext t; congr 1; ring
        rw [hsym]
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (1 / 2) * H12 g := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, H12_eq_iterated g g_measurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top H12_g_lt_top

lemma T2_lt_top : ∫⁻ x, ∫⁻ y, T2 x y < ⊤ := by
  rw [lintegral_lintegral_swap T2_measurable.aemeasurable]
  have hinner : ∀ y : ℝ, ∫⁻ x, T2 x y ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioi y, ENNReal.ofReal ((g t - g y) ^ 2 / (t - y) ^ 2) := by
    intro y
    let G : ℝ → ℝ → ℝ≥0∞ := fun x t =>
      if y < t ∧ t < x then ENNReal.ofReal ((g t - g y) ^ 2 / (x - y) ^ 3) else 0
    have hGm : Measurable (Function.uncurry G) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      · exact ENNReal.measurable_ofReal.comp
          ((((g_measurable.comp measurable_snd).sub measurable_const).pow_const 2).div
            ((measurable_fst.sub measurable_const).pow_const 3))
    have hT2_eq : ∀ x, T2 x y = ∫⁻ t, G x t := fun x => by
      dsimp [T2]
      by_cases hyx : y < x
      · rw [if_pos hyx, setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext t
        by_cases ht : t ∈ Ioo y x
        · rw [indicator_of_mem ht]; dsimp [G]; rw [if_pos (show y < t ∧ t < x from ht)]
        · rw [indicator_of_notMem ht]; dsimp [G]; rw [if_neg (show ¬ (y < t ∧ t < x) from ht)]
      · rw [if_neg hyx]
        symm
        have h0 : ∀ t, G x t = 0 := fun t => if_neg (fun hm => hyx (hm.1.trans hm.2))
        simp [h0]
    simp_rw [hT2_eq]
    rw [lintegral_lintegral_swap hGm.aemeasurable, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    by_cases hyt : y < t
    · rw [indicator_of_mem (show t ∈ Ioi y from hyt)]
      have hG_t : (fun x => G x t) =
          (Ioi t).indicator (fun x => ENNReal.ofReal ((g t - g y) ^ 2) * ENNReal.ofReal (1 / (x - y) ^ 3)) := by
        ext x
        by_cases htx : t < x
        · rw [indicator_of_mem (show x ∈ Ioi t from htx)]; dsimp [G]; rw [if_pos ⟨hyt, htx⟩, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
        · rw [indicator_of_notMem (show x ∉ Ioi t from htx)]; dsimp [G]; rw [if_neg (fun hm => htx hm.2)]
      rw [hG_t, lintegral_indicator measurableSet_Ioi,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hcube : ∫⁻ x in Ioi t, ENNReal.ofReal (1 / (x - y) ^ 3) =
          ENNReal.ofReal (1 / (2 * (t - y) ^ 2)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        have hadd := lintegral_add_right_eq_self (μ := volume)
          (fun x => (Ioi t).indicator (fun z => ENNReal.ofReal (1 / (z - y) ^ 3)) x) y
        rw [← hadd]
        have heq : (fun u => (Ioi t).indicator (fun z => ENNReal.ofReal (1 / (z - y) ^ 3)) (u + y)) =
            (Ioi (t - y)).indicator (fun u => ENNReal.ofReal (1 / u ^ 3)) := by
          ext u
          by_cases hu : t - y < u
          · rw [indicator_of_mem (show u + y ∈ Ioi t by simp; linarith), indicator_of_mem (show u ∈ Ioi (t - y) from hu)]
            congr 2; ring
          · rw [indicator_of_notMem (show u + y ∉ Ioi t by simp; linarith), indicator_of_notMem (show u ∉ Ioi (t - y) from hu)]
        rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_inv_cube (t - y) (sub_pos.mpr hyt)]
      rw [hcube, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
      apply le_of_eq; congr 1; field_simp [(sub_pos.mpr hyt).ne']
    · rw [indicator_of_notMem (show t ∉ Ioi y from hyt), mul_zero]
      have h0 : ∀ x, G x t = 0 := fun x => if_neg (fun hm => hyt hm.1)
      simp [h0]
  calc ∫⁻ y, ∫⁻ x, T2 x y
      ≤ ∫⁻ y, ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioi y, ENNReal.ofReal ((g t - g y) ^ 2 / (t - y) ^ 2) :=
        lintegral_mono hinner
    _ ≤ ∫⁻ y, ENNReal.ofReal (1 / 2) * ∫⁻ t, ENNReal.ofReal ((g y - g t) ^ 2 / (y - t) ^ 2) := by
        refine lintegral_mono fun y => ?_
        have hsym : (fun t => ENNReal.ofReal ((g t - g y) ^ 2 / (t - y) ^ 2)) =
            fun t => ENNReal.ofReal ((g y - g t) ^ 2 / (y - t) ^ 2) := by
          ext t; congr 1; ring
        rw [hsym]
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (1 / 2) * H12 g := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, H12_eq_iterated g g_measurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top H12_g_lt_top

lemma kernelG_memLp : MemLp kernelG 2 (volume.prod volume) := by
  rw [memLp_two_iff_integrable_sq kernelG_measurable.aestronglyMeasurable]
  refine ⟨(kernelG_measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq_enorm : (fun p : ℝ × ℝ => ‖(kernelG p) ^ 2‖ₑ) =
      fun p : ℝ × ℝ => ENNReal.ofReal ((kernelG p) ^ 2) := by
    ext p
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [heq_enorm]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((kernelG p) ^ 2)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (kernelG_measurable.pow_const 2)
  have hF_symm : ∀ x y, F (x, y) = F (y, x) := fun x y => by
    dsimp [F, kernelG]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
      congr 1
      have : 1 / (y - x) - Real.sqrt ((1 + g y) * (1 + g x)) / (phi y - phi x) =
          -(1 / (x - y) - Real.sqrt ((1 + g x) * (1 + g y)) / (phi x - phi y)) := by
        rw [show y - x = -(x - y) by ring, show phi y - phi x = -(phi x - phi y) by ring,
          div_neg, div_neg, mul_comm (1 + g y)]
        ring
      rw [this, neg_sq]
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let S' : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hS' : MeasurableSet S' := measurableSet_lt measurable_fst measurable_snd
  have hle_diag : ∀ p : ℝ × ℝ, F p ≤ S.indicator F p + S'.indicator F p := by
    intro p
    rcases lt_trichotomy p.2 p.1 with h | h | h
    · rw [indicator_of_mem (show p ∈ S from h)]; exact le_add_right le_rfl
    · have : F p = 0 := by dsimp [F, kernelG]; rw [if_pos h.symm]; simp
      rw [this]; exact zero_le'
    · rw [indicator_of_mem (show p ∈ S' from h)]; exact le_add_left le_rfl
  have hS'_eq : ∫⁻ p in S', F p ∂(volume.prod volume) = ∫⁻ p in S, F p ∂(volume.prod volume) := by
    rw [← lintegral_indicator hS', ← lintegral_indicator hS,
      lintegral_prod _ (hFm.indicator hS').aemeasurable,
      lintegral_prod _ (hFm.indicator hS).aemeasurable,
      lintegral_lintegral_swap (f := fun x y => S'.indicator F (x, y)) (hFm.indicator hS').aemeasurable]
    congr 1; ext x; congr 1; ext y
    by_cases hp : y < x
    · rw [indicator_of_mem (show (y, x) ∈ S' from hp), indicator_of_mem (show (x, y) ∈ S from hp)]
      exact hF_symm y x
    · rw [indicator_of_notMem (show (y, x) ∉ S' from hp),
        indicator_of_notMem (show (x, y) ∉ S from hp)]
  suffices hS_lt : ∫⁻ p in S, F p ∂(volume.prod volume) < ⊤ by
    calc ∫⁻ p, F p ∂(volume.prod volume)
        ≤ ∫⁻ p, (S.indicator F p + S'.indicator F p) ∂(volume.prod volume) := lintegral_mono hle_diag
      _ = (∫⁻ p in S, F p ∂(volume.prod volume)) + (∫⁻ p in S', F p ∂(volume.prod volume)) := by
          rw [lintegral_add_left (hFm.indicator hS), lintegral_indicator hS, lintegral_indicator hS']
      _ = (∫⁻ p in S, F p ∂(volume.prod volume)) + (∫⁻ p in S, F p ∂(volume.prod volume)) := by
          rw [hS'_eq]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hS_lt, hS_lt⟩
  let T3 : ℝ → ℝ → ℝ≥0∞ := fun x y => ENNReal.ofReal ((g x - g y) ^ 2 / (x - y) ^ 2)
  have hT3_lt : ∫⁻ x, ∫⁻ y, T3 x y < ⊤ := by
    rw [← H12_eq_iterated g g_measurable]; exact H12_g_lt_top
  rw [← lintegral_indicator hS, lintegral_prod _ (hFm.indicator hS).aemeasurable]
  have hpt : ∀ x y, S.indicator F (x, y) ≤ 2 * T1 x y + 2 * T2 x y + 2 * T3 x y := by
    intro x y
    by_cases hyx : y < x
    · rw [indicator_of_mem (show (x, y) ∈ S from hyx)]
      dsimp [F, T1, T2, T3]
      rw [if_pos hyx, if_pos hyx]
      exact kernelG_sq_bound hyx
    · rw [indicator_of_notMem (show (x, y) ∉ S from hyx)]
      exact zero_le'
  have hT3m : Measurable (Function.uncurry T3) :=
    ENNReal.measurable_ofReal.comp
      ((((g_measurable.comp measurable_fst).sub (g_measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  calc ∫⁻ x, ∫⁻ y, S.indicator F (x, y)
      ≤ ∫⁻ x, ∫⁻ y, (2 * T1 x y + 2 * T2 x y + 2 * T3 x y) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = 2 * (∫⁻ x, ∫⁻ y, T1 x y) + 2 * (∫⁻ x, ∫⁻ y, T2 x y) + 2 * (∫⁻ x, ∫⁻ y, T3 x y) := by
        have h1 : ∀ x, ∫⁻ y, (2 * T1 x y + 2 * T2 x y + 2 * T3 x y) =
            2 * (∫⁻ y, T1 x y) + 2 * (∫⁻ y, T2 x y) + 2 * (∫⁻ y, T3 x y) := fun x => by
          have m1 : Measurable (fun y => 2 * T1 x y) :=
            (T1_measurable.comp (measurable_const.prodMk measurable_id)).const_mul 2
          have m2 : Measurable (fun y => 2 * T2 x y) :=
            (T2_measurable.comp (measurable_const.prodMk measurable_id)).const_mul 2
          have m12 : Measurable (fun y => 2 * T1 x y + 2 * T2 x y) := m1.add m2
          rw [lintegral_add_left m12, lintegral_add_left m1,
            lintegral_const_mul' 2 _ (by norm_num), lintegral_const_mul' 2 _ (by norm_num),
            lintegral_const_mul' 2 _ (by norm_num)]
        simp_rw [h1]
        have im1 : Measurable (fun x => 2 * ∫⁻ y, T1 x y) :=
          (Measurable.lintegral_prod_right' T1_measurable).const_mul 2
        have im2 : Measurable (fun x => 2 * ∫⁻ y, T2 x y) :=
          (Measurable.lintegral_prod_right' T2_measurable).const_mul 2
        have im12 : Measurable (fun x => (2 * ∫⁻ y, T1 x y) + (2 * ∫⁻ y, T2 x y)) := im1.add im2
        rw [lintegral_add_left im12, lintegral_add_left im1,
          lintegral_const_mul' 2 _ (by norm_num), lintegral_const_mul' 2 _ (by norm_num),
          lintegral_const_mul' 2 _ (by norm_num)]
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) T1_lt_top,
          ENNReal.mul_lt_top (by norm_num) T2_lt_top⟩,
         ENNReal.mul_lt_top (by norm_num) hT3_lt⟩

lemma kernel_memLp : MemLp (kernel phi) 2 (volume.prod volume) :=
  kernelG_memLp.ae_eq kernel_ae_eq_kernelG.symm

lemma phi_isCQuestion : IsCQuestion phi :=
  ⟨⟨4, by norm_num, fun _ hx => phiFun_eq_self hx⟩,
    pullbackVolume_ac_volume,
    volume_ac_pullbackVolume,
    kernel_memLp⟩

end OMA.P_mo_79864

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79864.main) := by
  intro hmain
  exact OMA.P_mo_79864.phi_not_contDiff (hmain OMA.P_mo_79864.phi OMA.P_mo_79864.phi_isCQuestion)

