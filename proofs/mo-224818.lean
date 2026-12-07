import OMAStatements.S_mo_224818

open OMA.S_mo_224818

open MeasureTheory

namespace OMA.P_mo_224818

lemma fwd {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ)
    (hg : Measurable g) (h : HasSteinPair μ g) : (∫ x, g x ∂μ) = 0 := by
  obtain ⟨ρ, rate, h0, h1, hfst, hswap, hint⟩ := h
  have hsnd : ρ.map Prod.snd = μ := by
    have h3 : (ρ.map Prod.swap).map Prod.fst = ρ.map Prod.snd := by
      rw [Measure.map_map measurable_fst measurable_swap]
      rfl
    rw [← h3, hswap, hfst]
  have h := hint Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, one_mul, Measure.restrict_univ] at h
  have h2 : ∫ x, g x ∂(ρ.map Prod.snd) = ∫ z, g z.2 ∂ρ :=
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable
  rw [hsnd] at h2
  rw [← h2] at h
  have h4 : rate * (∫ x, g x ∂μ) = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · exact h5

lemma bwd {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hg : Measurable g) (hgi : Integrable g μ) (h0 : (∫ x, g x ∂μ) = 0) :
    HasSteinPair μ g := by
  have hd : Measurable (fun x : Ω => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨(2⁻¹ : ENNReal) • μ.map (fun x : Ω => (x, x)) + (2⁻¹ : ENNReal) • μ.prod μ,
    1 / 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      Measure.map_map measurable_fst hd, Measure.map_fst_prod, measure_univ, one_smul]
    have h1 : (Prod.fst ∘ fun x : Ω => (x, x)) = id := rfl
    rw [h1, Measure.map_id, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  · rw [Measure.map_add _ _ measurable_swap, Measure.map_smul, Measure.map_smul,
      Measure.map_map measurable_swap hd, Measure.prod_swap]
    rfl
  · intro s hs
    have hF : Measurable (fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) :=
      ((measurable_const.indicator hs).comp measurable_fst).mul (hg.comp measurable_snd)
    have hcomp : ((fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) ∘
        fun x : Ω => (x, x)) = s.indicator g := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    have hi1 : Integrable (fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2)
        (μ.map (fun x : Ω => (x, x))) := by
      rw [integrable_map_measure hF.aestronglyMeasurable hd.aemeasurable, hcomp]
      exact hgi.indicator hs
    have hind : Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hs
    have hi2 : Integrable (fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2)
        (μ.prod μ) := hind.mul_prod hgi
    have e1 : ∫ z, s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2 ∂(μ.map (fun x : Ω => (x, x)))
        = ∫ x in s, g x ∂μ := by
      rw [integral_map hd.aemeasurable hF.aestronglyMeasurable, ← integral_indicator hs]
      exact congrArg (fun f : Ω → ℝ => ∫ x, f x ∂μ) hcomp
    have e2 : ∫ z, s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2 ∂(μ.prod μ) = 0 := by
      rw [integral_prod_mul (s.indicator (fun _ : Ω => (1 : ℝ))) g, h0, mul_zero]
    rw [integral_add_measure (hi1.smul_measure (by simp)) (hi2.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, e1, e2]
    simp
    norm_num

end OMA.P_mo_224818

theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n μ _ g _ hg hgi
  exact ⟨OMA.P_mo_224818.fwd μ g hg, OMA.P_mo_224818.bwd μ g hg hgi⟩
