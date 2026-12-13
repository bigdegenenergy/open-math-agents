import OMAStatements.S_mo_48088

open OMA.S_mo_48088
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_48088.main := by
  intro X _ T μ _ hT hμ hS
  obtain ⟨S, hS, hpos, hlt⟩ := hS
  let diag : X → X × X := fun x => (x, x)
  have hd : Measurable diag := measurable_id.prodMk measurable_id
  refine ⟨μ.map diag, μ.isProbabilityMeasure_map hd.aemeasurable, ?_, ?_, ?_⟩
  · calc
      (μ.map diag).map (Prod.map T T) = μ.map (Prod.map T T ∘ diag) :=
        Measure.map_map (hT.prodMap hT) hd
      _ = μ.map (diag ∘ T) := rfl
      _ = (μ.map T).map diag := (Measure.map_map hd hT).symm
      _ = μ.map diag := by rw [hμ]
  · simpa only [hμ] using (Measure.map_prod_map μ μ hT hT).symm
  · intro heq
    have hpre : diag ⁻¹' (S ×ˢ Sᶜ) = ∅ := by
      ext x
      simp [diag]
    have hcompl : μ Sᶜ ≠ 0 := by
      intro hz
      have hone := prob_add_prob_compl (μ := μ) hS
      rw [hz, add_zero] at hone
      exact (ne_of_lt hlt) hone
    have hrect := congrArg (fun ν : Measure (X × X) => ν (S ×ˢ Sᶜ)) heq
    change (μ.map diag) (S ×ˢ Sᶜ) = (μ.prod μ) (S ×ˢ Sᶜ) at hrect
    rw [Measure.map_apply hd (hS.prod hS.compl), hpre, measure_empty,
      Measure.prod_prod] at hrect
    exact (ne_of_gt (ENNReal.mul_pos (ne_of_gt hpos) hcompl)) hrect.symm
