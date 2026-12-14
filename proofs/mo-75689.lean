import OMAStatements.S_mo_75689

open OMA.S_mo_75689

theorem OMA.solution : type_of% @OMA.S_mo_75689.main := by
  intro n s _hs A hA hpos htop
  refine ⟨(MeasureTheory.Measure.hausdorffMeasure s A)⁻¹ •
      (MeasureTheory.Measure.hausdorffMeasure s).restrict A, ?_, ?_, ?_, ?_⟩
  · constructor
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' htop
  · rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply' hA, smul_eq_mul,
      Set.compl_inter_self, MeasureTheory.measure_empty, mul_zero]
  · intro B _hB hBA
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply' hA, smul_eq_mul,
      Set.inter_eq_left.mpr hBA]
  · intro f hf B _hB
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.restrict_apply' hA, MeasureTheory.Measure.restrict_apply' hA,
      smul_eq_mul, smul_eq_mul]
    congr 1
    conv_lhs => rw [← hf, ← Set.image_inter f.injective]
    exact IsometryEquiv.hausdorffMeasure_image f s (B ∩ A)
