import OMAStatements.S_mo_160113

open OMA.S_mo_160113 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  intro n _ _ μ _
  let g (v : EuclideanSpace ℝ (Fin (n + 1))) (ξ : Sphere n) : ℝ :=
    |@inner ℝ _ _ ξ.1 v|
  have hg (v : EuclideanSpace ℝ (Fin (n + 1))) : Continuous (g v) :=
    ((continuous_subtype_val.inner continuous_const : Continuous
      (fun ξ : Sphere n => @inner ℝ _ _ ξ.1 v))).abs
  have hnonneg (v : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ g v :=
    fun ξ => abs_nonneg _
  have hint (v : EuclideanSpace ℝ (Fin (n + 1))) : Integrable (g v) μ := by
    refine (integrable_const ‖v‖).mono (hg v).aestronglyMeasurable (ae_of_all μ ?_)
    intro ξ
    have hξ : ‖ξ.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using ξ.property
    have hbound : ‖@inner ℝ _ _ ξ.1 v‖ ≤ ‖ξ.1‖ * ‖v‖ := norm_inner_le_norm ξ.1 v
    simpa only [g, Real.norm_eq_abs, abs_abs, abs_of_nonneg (norm_nonneg v), hξ, one_mul]
      using hbound
  have hzero (v : EuclideanSpace ℝ (Fin (n + 1))) :
      cosineTransform μ v = 0 ↔ ∀ ξ ∈ μ.support, @inner ℝ _ _ ξ.1 v = 0 := by
    change (∫ ξ, g v ξ ∂μ) = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg (hnonneg v) (hint v)]
    constructor
    · intro h ξ hξ
      have hclosed : IsClosed {x | g v x = 0} := isClosed_eq (hg v) continuous_const
      have hsub := μ.support_subset_of_isClosed hclosed h
      exact abs_eq_zero.mp (hsub hξ)
    · intro h
      filter_upwards [μ.support_mem_ae] with ξ hξ
      change |@inner ℝ _ _ ξ.1 v| = 0
      rw [h ξ hξ, abs_zero]
  refine ⟨fun v => integral_nonneg (hnonneg v), ?_, ?_, ?_⟩
  · intro c v
    change (∫ ξ, g (c • v) ξ ∂μ) = |c| * ∫ ξ, g v ξ ∂μ
    simp only [g, real_inner_smul_right, abs_mul, integral_const_mul]
  · intro v w
    change (∫ ξ, g (v + w) ξ ∂μ) ≤ (∫ ξ, g v ξ ∂μ) + (∫ ξ, g w ξ ∂μ)
    rw [← integral_add (hint v) (hint w)]
    refine integral_mono (hint (v + w)) ((hint v).add (hint w)) ?_
    intro ξ
    simpa only [g, inner_add_right] using
      (abs_add_le (@inner ℝ _ _ ξ.1 v) (@inner ℝ _ _ ξ.1 w))
  · constructor
    · intro hn v hv
      by_contra h
      apply hv (hn v ((hzero v).2 ?_))
      intro ξ hξ
      by_contra hne
      exact h ⟨ξ, hξ, hne⟩
    · intro hs v hz
      by_contra hv
      obtain ⟨ξ, hξ, hne⟩ := hs v hv
      exact hne ((hzero v).1 hz ξ hξ)
