import OMAStatements.S_mo_41855

open MeasureTheory OMA.S_mo_41855
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α Ω _ _ μ P _ V p hp hpos f hf X
  let ν := (μ.restrict V).withDensity (fun x => (p x : ℝ≥0∞))
  let g := fun x => f x / (p x : ℝ)
  have hcancel : (fun x => p x • g x) =ᵐ[μ.restrict V] f := by
    filter_upwards [hpos] with x hx
    have hx' : (p x : ℝ) ≠ 0 := by exact_mod_cast hx
    change (p x : ℝ) * (f x / (p x : ℝ)) = f x
    field_simp
  have hg : Integrable g ν :=
    (integrable_withDensity_iff_integrable_smul hp).2 ((integrable_congr hcancel).2 hf)
  have hmean : (∫ x, g x ∂ν) = ∫ x in V, f x ∂μ :=
    (integral_withDensity_eq_integral_smul hp g).trans (integral_congr_ae hcancel)
  constructor
  · intro hX n hn
    have hcomp (i : ℕ) : Integrable (fun ω => g (X i ω)) P :=
      (hX i).integrable_comp_of_integrable hg
    have hpoint (i : ℕ) : (∫ ω, g (X i ω) ∂P) = ∫ x, g x ∂ν := by
      have hm : Measure.map (X i) P = ν := (hX i).map_eq
      rw [← hm]
      exact (integral_map (hX i).measurable.aemeasurable (hm.symm ▸ hg.aestronglyMeasurable)).symm
    change (∫ ω, (∑ i ∈ Finset.range n, g (X i ω)) / (n : ℝ) ∂P) = ∫ x in V, f x ∂μ
    rw [integral_div, integral_finsetSum (f := fun i ω => g (X i ω)) _ (fun i _ => hcomp i)]
    simp only [hpoint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    rw [mul_comm, mul_div_cancel_right₀ _ hn', hmean]
  · intro h
    have hlim : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => sampleMean X g n ω)
        Filter.atTop (nhds (∫ x, g x ∂ν)) := h g hg
    rw [hmean] at hlim
    exact hlim
