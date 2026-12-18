import OMAReductions.R_mo_486856_R1

-- Credit: @bigdegenenergy

open Filter MeasureTheory
open scoped Topology

private lemma uniform_ball_average_limit {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} {x : X} (hg : ContinuousAt g x) :
    Tendsto
      (fun r : ℝ =>
        (∫ y in Metric.ball x r, |g y - g x| ∂μ) / μ.real (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hg (ε / 2) (by positivity)
  have hrδ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hrδ] with r hr
  let s := Metric.ball x r
  have hl : 0 ≤ ∫ y in s, |g y - g x| ∂μ :=
    integral_nonneg fun _ => abs_nonneg _
  have hu : (∫ y in s, |g y - g x| ∂μ) ≤ μ.real s * (ε / 2) := by
    calc
      (∫ y in s, |g y - g x| ∂μ) ≤ ∫ _ in s, ε / 2 ∂μ := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun _ => abs_nonneg _
        · exact integrable_const _
        · filter_upwards [ae_restrict_mem (μ := μ) (s := s) measurableSet_ball] with y hy
          exact (show |g y - g x| < ε / 2 by
            simpa only [Real.dist_eq] using hclose (lt_trans (Metric.mem_ball.1 hy) hr)).le
      _ = μ.real s * (ε / 2) := by rw [setIntegral_const, smul_eq_mul]
  change dist ((∫ y in s, |g y - g x| ∂μ) / μ.real s) 0 < ε
  have hm : 0 ≤ μ.real s := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hl hm)]
  rcases hm.eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact hε
  · have hb := (div_le_iff₀ hp).2 (hu.trans_eq (mul_comm _ _))
    exact hb.trans_lt (by linarith)

theorem OMA.solution : OMA.R_mo_486856_R1.H1 := by
  unfold OMA.R_mo_486856_R1.H1
  intro μ hμ f _ ⟨g, hg, hfg⟩
  letI : MeasurableSpace C(unitInterval, ℝ) := borel _
  letI : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩
  haveI := hμ.1
  filter_upwards [hfg] with x hx
  have hlimit := uniform_ball_average_limit μ (x := x) hg.continuousAt
  convert hlimit using 1
  funext r
  rw [hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hfg (s := Metric.ball x r)] with y hy
  rw [hy]
