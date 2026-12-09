import OMAStatements.S_mo_265601

open OMA.S_mo_265601

theorem OMA.solution : type_of% @OMA.S_mo_265601.main := by
  refine ⟨1, Complex.I, fun x => ((|x| : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    have h1 : (1 : ℂ) ∈ Submodule.span ℂ ({1, Complex.I} : Set ℂ) :=
      Submodule.subset_span (by simp)
    simpa using Submodule.smul_mem _ z h1
  · exact Complex.continuous_ofReal.comp continuous_abs
  · intro φ _ _
    simp [Complex.I_sq]
  · rintro ⟨v, hv, huv⟩
    have hc : Continuous fun x : ℝ => ((|x| : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_abs
    have heq := (Continuous.ae_eq_iff_eq MeasureTheory.volume hc hv.continuous).mp huv
    have hd : DifferentiableAt ℝ v 0 := (hv.differentiable (by simp)).differentiableAt
    have hre : DifferentiableAt ℝ (fun x => (v x).re) 0 :=
      Complex.reCLM.differentiableAt.comp 0 hd
    apply not_differentiableAt_abs_zero
    have : (fun x => (v x).re) = (abs : ℝ → ℝ) := by
      funext x
      rw [← heq]
      simp
    rwa [this] at hre
