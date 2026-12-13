import OMAStatements.S_mo_176352

open OMA.S_mo_176352
open Filter MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_176352.main := by
  intro Ω E mΩ nE μ hμ u lam hlim
  constructor
  · intro hneg
    have hzero : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => u t ω) atTop (nhds 0) := by
      filter_upwards [hlim] with ω hω
      obtain ⟨hpos, hrate⟩ := hω
      have hdecay : Tendsto (fun t : ℝ => Real.exp (lam / 2 * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (show lam / 2 < 0 by linarith))
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (u t ω)) ?_ hdecay
      filter_upwards [hrate.eventually_lt_const (show lam < lam / 2 by linarith),
        eventually_gt_atTop (0 : ℝ)] with t ht htpos
      exact (Real.log_le_iff_le_exp (hpos t htpos.le)).mp
        (le_of_lt ((div_lt_iff₀ htpos).mp ht))
    refine ⟨hzero, ?_⟩
    intro f C hcont hbound hmeas
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := atTop) (F := fun t : ℝ => fun ω => f (u t ω))
      (f := fun _ => f 0) (fun _ => C)
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t => Eventually.of_forall fun ω => hbound (u t ω))
      (integrable_const C)
      (hzero.mono fun ω hω => (hcont.tendsto 0).comp hω)
    simpa only [integral_const, probReal_univ, one_smul] using h
  · intro htight
    by_contra! hposlam
    obtain ⟨M, hM⟩ := htight (1 / 2) (ENNReal.half_pos one_ne_zero)
    let A (s : ℝ) : Set Ω := {ω | ∀ t : ℝ, 0 ≤ t → s ≤ t → M < ‖u t ω‖}
    have hmono : Monotone A := by
      intro a b hab ω hω t ht hbt
      exact hω t ht (hab.trans hbt)
    have hfull : ∀ᵐ ω ∂μ, ω ∈ ⋃ s, A s := by
      filter_upwards [hlim] with ω hω
      obtain ⟨hpos, hrate⟩ := hω
      have hgrow : Tendsto (fun t : ℝ => Real.exp (lam / 2 * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (tendsto_id.const_mul_atTop (half_pos hposlam))
      have hlarge : ∀ᶠ t : ℝ in atTop, M < ‖u t ω‖ := by
        filter_upwards [hrate.eventually_const_lt (show lam / 2 < lam by linarith),
          eventually_gt_atTop (0 : ℝ), hgrow.eventually_gt_atTop M] with t ht htpos hexp
        exact hexp.trans ((Real.lt_log_iff_exp_lt (hpos t htpos.le)).mp
          ((lt_div_iff₀ htpos).mp ht))
      obtain ⟨s, hs⟩ := eventually_atTop.mp hlarge
      exact mem_iUnion.mpr ⟨s, fun t _ hst => hs t hst⟩
    have hnull : μ (⋃ s, A s)ᶜ = 0 := ae_iff.mp hfull
    have hle : μ (⋃ s, A s) ≤ 1 / 2 := by
      rw [hmono.measure_iUnion]
      refine iSup_le fun s => le_trans (measure_mono ?_) (hM (max s 0) (le_max_right _ _))
      exact fun ω hω => hω (max s 0) (le_max_right _ _) (le_max_left _ _)
    have hone : 1 ≤ μ (⋃ s, A s) := by
      have h := measure_union_le (μ := μ) (⋃ s, A s) (⋃ s, A s)ᶜ
      rwa [union_compl_self, measure_univ, hnull, add_zero] at h
    exact ENNReal.one_half_lt_one.not_ge (by simpa [one_div] using hone.trans hle)
