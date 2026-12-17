import OMAStatements.S_mo_248389

open OMA.S_mo_248389

namespace OMA.P_mo_248389

open MeasureTheory

lemma eq_borel (F : MeasurableSpace ℝ) (hF : F ≤ borel ℝ)
    (h1 : @MeasurableSpace.CountablyGenerated ℝ F)
    (h2 : @MeasurableSingletonClass ℝ F) : F = borel ℝ := by
  refine le_antisymm hF ?_
  intro s hs
  have hsep : @MeasurableSpace.SeparatesPoints ℝ F := inferInstance
  have hcs : @MeasurableSpace.CountablySeparated ℝ F := inferInstance
  have hmeas : @Measurable ℝ ℝ Real.measurableSpace F id := fun t ht => hF t ht
  have he := @Measurable.measurableEmbedding ℝ ℝ F id hcs Real.measurableSpace inferInstance
    hmeas Function.injective_id
  have := @MeasurableEmbedding.measurableSet_image' ℝ ℝ Real.measurableSpace F id he s hs
  simpa using this

end OMA.P_mo_248389

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG hFc hGc hFs hGs f hf hint
  refine ⟨OMA.P_mo_248389.eq_borel F hF hFc hFs, OMA.P_mo_248389.eq_borel G hG hGc hGs, ?_⟩
  clear hFc hGc hFs hGs hF hG
  clear F G
  have hflt : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), f x < ⊤ :=
    MeasureTheory.ae_lt_top hf (by rw [hint]; exact ENNReal.one_ne_top)
  rw [MeasureTheory.integrable_withDensity_iff hf hflt]
  rw [← MeasureTheory.integrable_neg_iff]
  apply iff_of_eq
  congr 1
  funext x
  simp only [Pi.neg_apply]
  ring
