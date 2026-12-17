import OMAStatements.S_mo_152938

open OMA.S_mo_152938

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨fun y => y⁻¹, ?_, measure_Ioo_lt_top, ?_, ?_⟩
  · exact (contDiffOn_inv ℝ).mono (fun y hy => by simp [ne_of_gt hy.1])
  · intro H hH x hx
    refine ⟨min (x / 2) (H * x / 8), lt_min (by linarith [hx.1]) (by nlinarith [hx.1]), ?_⟩
    intro r hr hrδ
    have hr1 : r < x / 2 := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hr2 : r < H * x / 8 := lt_of_lt_of_le hrδ (min_le_right _ _)
    have hx0 : 0 < x := hx.1
    calc (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖y⁻¹‖)
        ≤ ∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal (2 / x) := by
          apply setLIntegral_mono measurable_const
          intro y hy
          apply ENNReal.ofReal_le_ofReal
          have hy1 := hy.1
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy1
          have hy0 : x / 2 < y := by linarith [hy1.1]
          have hypos : 0 < y := by linarith
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos)]
          rw [inv_eq_one_div, div_le_div_iff₀ hypos hx0]
          linarith
      _ = ENNReal.ofReal (2 / x) * volume (Metric.ball x r ∩ Ioo 0 1) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / x) * volume (Metric.ball x r) := by
          gcongr
          exact inter_subset_left
      _ = ENNReal.ofReal (2 / x * (2 * r)) := by
          rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
      _ < ENNReal.ofReal H := by
          rw [ENNReal.ofReal_lt_ofReal_iff hH]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hx0]
          nlinarith
  · by_contra h
    have hI : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 1) := by
      refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [lt_top_iff_ne_top]
      have e : ∀ a : ℝ, ‖a⁻¹‖ₑ = ENNReal.ofReal ‖a⁻¹‖ := fun a => (ofReal_norm a⁻¹).symm
      simp_rw [e]
      exact h
    have : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 0 1 := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simp [intervalIntegrable_inv_iff] at this
