import OMAStatements.S_mo_344508

open OMA.S_mo_344508
open MeasureTheory Metric.Snowflaking
open scoped MeasureTheory NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_344508.main := by
  intro s hs
  letI : MeasurableSpace (SnowflakedReal s hs) := borel _
  letI : BorelSpace (SnowflakedReal s hs) := ⟨rfl⟩
  let f : ℝ ≃ SnowflakedReal s hs := toSnowflaking
  let t := Set.Icc (0 : ℝ) 1
  change μH[s] (f '' t) = 1
  have hspos : 0 < s := zero_lt_one.trans hs
  let r : ℝ≥0 := ⟨s⁻¹, (inv_pos.mpr hspos).le⟩
  let q : ℝ≥0 := ⟨s, hspos.le⟩
  have hr : (r : ℝ) = s⁻¹ := rfl
  have hq : (q : ℝ) = s := rfl
  have hf : HolderOnWith 1 r f t := by
    intro x _ y _
    change edist (toSnowflaking x : SnowflakedReal s hs) (toSnowflaking y) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * edist x y ^ s⁻¹
    simp
  have hg : HolderOnWith 1 q f.symm (f '' t) := by
    intro x _ y _
    change edist (ofSnowflaking x) (ofSnowflaking y) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * edist x y ^ s
    rw [edist_ofSnowflaking_ofSnowflaking]
    simp
  have ht : μH[1] t = 1 := by
    rw [hausdorffMeasure_real]
    norm_num [t, Real.volume_Icc]
  apply le_antisymm
  · have h := hf.hausdorffMeasure_image_le (show 0 < r from inv_pos.mpr hspos) hspos.le
    simpa only [hr, ENNReal.coe_one, ENNReal.one_rpow, one_mul,
      inv_mul_cancel₀ hspos.ne', ht] using h
  · have h := hg.hausdorffMeasure_image_le (show 0 < q from hspos)
      (d := 1) zero_le_one
    simpa only [hq, f.symm_image_image, ENNReal.coe_one, ENNReal.one_rpow,
      one_mul, mul_one, ht] using h
