import OMAReductions.R_mo_397058_R1

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_397058 (Space)

theorem OMA.solution : OMA.R_mo_397058_R1.H1 := by
  intro n p u hp₀ hp_top hu hv
  obtain ⟨v, huv, huc⟩ := hv
  have hLp : MemLp v p volume := (memLp_congr_ae huv).mp hu
  obtain ⟨r, hr, hdist⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  let m := volume (Metric.ball (0 : Space n) r)
  have hm : 0 < m := Metric.measure_ball_pos volume _ hr
  have hm_top : m ≠ ⊤ := measure_ball_lt_top.ne
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hq : 0 ≤ 1 / p.toReal := by positivity
  let a := m ^ (1 / p.toReal)
  have ha : 0 < a := ENNReal.rpow_pos_of_nonneg hm hq
  have ha_top : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq hm_top
  let K := eLpNorm v p volume / a
  have hK : K ≠ ⊤ := ENNReal.div_ne_top hLp.eLpNorm_ne_top ha.ne'
  apply (memLp_congr_ae huv).mpr
  refine memLp_top_of_bound hLp.aestronglyMeasurable (K.toReal + 1) (ae_of_all _ ?_)
  intro x
  let t := ENNReal.ofReal (‖v x‖ - 1)
  have hsub : Metric.ball x r ⊆ {y | t ^ p.toReal ≤ ‖v y‖ₑ ^ p.toReal} := by
    intro y hy
    have hxy : dist (v x) (v y) < 1 := by
      rw [dist_comm]
      exact hdist hy
    have hnorm : ‖v x‖ - 1 ≤ ‖v y‖ := by
      rw [dist_eq_norm] at hxy
      linarith [norm_sub_norm_le (v x) (v y)]
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hball : m ≤ volume {y | t ^ p.toReal ≤ ‖v y‖ₑ ^ p.toReal} :=
    (Measure.addHaar_ball_center volume x r).ge.trans (measure_mono hsub)
  have hbound : (t ^ p.toReal * m) ^ (1 / p.toReal) ≤ eLpNorm v p volume :=
    calc
      _ ≤ (t ^ p.toReal * volume {y | t ^ p.toReal ≤ ‖v y‖ₑ ^ p.toReal}) ^ (1 / p.toReal) := by
        apply ENNReal.rpow_le_rpow _ hq
        gcongr
      _ ≤ _ := pow_mul_meas_ge_le_eLpNorm volume hp₀ hp_top hLp.aestronglyMeasurable _
  rw [ENNReal.mul_rpow_of_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
    hm_top, ← ENNReal.rpow_mul, show p.toReal * (1 / p.toReal) = 1 by field_simp,
    ENNReal.rpow_one] at hbound
  have ht : t ≤ K := (ENNReal.le_div_iff_mul_le (Or.inl ha.ne') (Or.inl ha_top)).mpr hbound
  have hreal : ‖v x‖ - 1 ≤ K.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal hK]
    exact ht
  linarith
