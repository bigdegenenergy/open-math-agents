import OMAStatements.S_mo_496651

open OMA.S_mo_496651 MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_496651.main := by
  rintro ⟨g, hg, h⟩
  have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) := by
    rw [isFiniteMeasure_restrict]; simp
  have hgi : IntegrableOn g (Icc (0:ℝ) 1) := hg.integrable (by norm_num)
  have hai : IntegrableOn (fun x => |g x|) (Icc (0:ℝ) 1) := hgi.abs
  set F : ℝ → ℝ := fun u => ∫ x in u..1, |g x| with hF
  have hcont : ContinuousOn F (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := (0:ℝ))
      (b := 1) (f := fun x => |g x|) (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at this
  have hF1 : F 1 = 0 := intervalIntegral.integral_same
  have ht : Tendsto F (𝓝[Ioo 0 1] 1) (𝓝 0) := by
    have := hcont 1 (right_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, hF1] at this
    exact this.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have : NeBot (𝓝[Ioo (0:ℝ) 1] 1) := right_nhdsWithin_Ioo_neBot zero_lt_one
  obtain ⟨u, hu, hFu⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have h1 := h 1 (right_mem_Icc.2 zero_le_one)
  have h2 := h u ⟨hu.1.le, hu.2.le⟩
  have i1 : Integrable (fun x => min x 1 * g x) (volume.restrict (Icc (0:ℝ) 1)) :=
    Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  have i2 : Integrable (fun x => min x u * g x) (volume.restrict (Icc (0:ℝ) 1)) :=
    Integrable.of_integral_ne_zero (by rw [h2]; exact hu.1.ne')
  have hdiff : ∫ x in Icc (0:ℝ) 1, (min x 1 * g x - min x u * g x) = 1 - u := by
    rw [integral_sub i1 i2, h1, h2]
  have hbound : ‖∫ x in Icc (0:ℝ) 1, (min x 1 * g x - min x u * g x)‖ ≤
      ∫ x in Icc (0:ℝ) 1, (1 - u) * (Ioc u 1).indicator (fun x => |g x|) x := by
    apply norm_integral_le_of_norm_le
    · exact (hai.indicator measurableSet_Ioc).const_mul (1 - u)
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall (fun x hx => ?_)
      by_cases hxu : x ≤ u
      · have hn : x ∉ Ioc u 1 := fun hm => absurd hm.1 (not_lt.2 hxu)
        rw [Set.indicator_of_notMem hn, min_eq_left hx.2, min_eq_left hxu]
        simp
      · rw [not_le] at hxu
        rw [Set.indicator_of_mem (show x ∈ Ioc u 1 from ⟨hxu, hx.2⟩), min_eq_left hx.2, min_eq_right hxu.le, ← sub_mul,
          Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.2 hxu)]
        exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (abs_nonneg _)
  have hI : ∫ x in Icc (0:ℝ) 1, (1 - u) * (Ioc u 1).indicator (fun x => |g x|) x
      = (1 - u) * F u := by
    rw [integral_const_mul, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1.le le_rfl)),
      ← intervalIntegral.integral_of_le hu.2.le]
  rw [hdiff, hI, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hu.2)] at hbound
  have hpos : 0 < 1 - u := sub_pos.2 hu.2
  nlinarith
