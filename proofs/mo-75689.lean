import OMAStatements.S_mo_75689

open OMA.S_mo_75689
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_75689.main := by
  intro n K d hd hpos
  let f : K → EuclideanSpace ℝ (Fin n) := Subtype.val
  have hf : Isometry f := by
    intro x y
    rfl
  have hrange : Set.range f = K := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hmap : Measure.map f (μH[d] : Measure K) = (μH[d]).restrict K := by
    rw [hf.map_hausdorffMeasure (Or.inl hd), hrange]
  have hmass : (μH[d] : Measure K) Set.univ = μH[d] K := by
    calc
      _ = Measure.map f (μH[d] : Measure K) Set.univ := by
        rw [Measure.map_apply hf.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      _ = _ := by rw [hmap, Measure.restrict_apply_univ]
  have smul_mass (c : ℝ≥0∞) :
      (c • (μH[d] : Measure K)) Set.univ = c * μH[d] K := by
    rw [Measure.smul_apply, hmass, smul_eq_mul]
  constructor
  · rintro ⟨ν, ⟨hν, c, rfl, _⟩, _⟩
    have h : c * μH[d] K = 1 := (smul_mass c).symm.trans hν.measure_univ
    by_contra hfinite
    have htop : μH[d] K = ∞ := top_unique (le_of_not_gt hfinite)
    by_cases hc : c = 0
    · rw [hc, zero_mul] at h
      exact zero_ne_one h
    · rw [htop, ENNReal.mul_top hc] at h
      exact ENNReal.top_ne_one h
  · intro hfinite
    let c : ℝ≥0∞ := (μH[d] K)⁻¹
    refine ⟨c • (μH[d] : Measure K), ⟨⟨?_⟩, c, rfl, ?_⟩, ?_⟩
    · rw [smul_mass]
      exact ENNReal.inv_mul_cancel hpos.ne' hfinite.ne
    · change Measure.map f (c • (μH[d] : Measure K)) = _
      rw [Measure.map_smul, hmap]
    · rintro ν ⟨hν, b, rfl, _⟩
      have hb : b * μH[d] K = 1 := (smul_mass b).symm.trans hν.measure_univ
      have hbc : b = c := ENNReal.eq_inv_of_mul_eq_one_left hb
      rw [hbc]
