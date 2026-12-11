import OMAStatements.S_arxiv_1911_13095

open OMA.S_arxiv_1911_13095
open Set MeasureTheory ProbabilityTheory

namespace OMA.P_arxiv_1911_13095

theorem pathSup (t z : ℝ) (ht : 1 ≤ t) (ht2 : t ≤ 2) :
    sSup ((fun s : ℝ => |(if 1 ≤ min s t then 1 else 0) -
      (if t ≤ s then z else 0)|) '' Icc (0 : ℝ) 2) =
      max (if 1 < t then 1 else 0) |1 - z| := by
  let f (s : ℝ) := |(if 1 ≤ min s t then 1 else 0) - (if t ≤ s then z else 0)|
  let b : ℝ := max (if 1 < t then 1 else 0) |1 - z|
  change sSup (f '' Icc 0 2) = b
  have hv : |1 - z| ∈ f '' Icc 0 2 := by
    refine ⟨t, ⟨by linarith, ht2⟩, ?_⟩
    simp [f, ht]
  have hub : b ∈ upperBounds (f '' Icc 0 2) := by
    rintro _ ⟨s, _, rfl⟩
    by_cases hts : t ≤ s
    · have hs : 1 ≤ s := ht.trans hts
      simpa [f, hts, le_min_iff, hs, ht, b] using
        (le_max_right (if 1 < t then 1 else 0) |1 - z|)
    · by_cases hs : 1 ≤ s
      · have ht' : 1 < t := lt_of_le_of_lt hs (lt_of_not_ge hts)
        simp [f, hts, le_min_iff, hs, ht, b, ht', le_max_iff]
      · simpa [f, hts, le_min_iff, hs, b] using
          (abs_nonneg (1 - z)).trans (le_max_right (if 1 < t then 1 else 0) |1 - z|)
  have hupper : BddAbove (f '' Icc 0 2) := ⟨b, hub⟩
  have hlower := le_csSup hupper hv
  refine le_antisymm (csSup_le ⟨_, hv⟩ hub) ?_
  apply max_le _ hlower
  by_cases ht' : 1 < t
  · have hOne : (1 : ℝ) ∈ f '' Icc 0 2 := by
      refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp [f, le_min_iff, ht, not_le_of_gt ht']
    simpa [ht'] using le_csSup hupper hOne
  · simpa [ht'] using (abs_nonneg (1 - z)).trans hlower

theorem indicatorGap :
    (fun z : ℝ => max 1 |1 - z| - |1 - z|) =
      (Ioo (0 : ℝ) 2).indicator (fun z => 1 - |1 - z|) := by
  funext z
  have hmem : z ∈ Ioo (0 : ℝ) 2 ↔ |1 - z| < 1 := by
    rw [mem_Ioo, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases hz : z ∈ Ioo (0 : ℝ) 2
  · simp [hz, max_eq_left (hmem.mp hz).le]
  · simp [hz, max_eq_right (le_of_not_gt (mt hmem.mpr hz))]

end OMA.P_arxiv_1911_13095

open OMA.P_arxiv_1911_13095

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_13095.main := by
  let μ := gaussianReal 0 1
  let e := ∫ z in Ioo (0 : ℝ) 2, 1 - |1 - z| ∂μ
  have hi : Integrable (fun z : ℝ => z) μ :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have ha : Integrable (fun z : ℝ => |1 - z|) μ := (hc.sub hi).abs
  have hm : Integrable (fun z : ℝ => max 1 |1 - z|) μ := hc.sup ha
  have heq : (∫ z, max 1 |1 - z| ∂μ) - (∫ z, |1 - z| ∂μ) = e := by
    rw [← integral_sub hm ha, indicatorGap, integral_indicator measurableSet_Ioo]
  have he : 0 < e := by
    rw [← heq, ← integral_sub hm ha]
    refine (integral_pos_iff_support_of_nonneg (fun z => sub_nonneg.mpr (le_max_right _ _))
      (hm.sub ha)).mpr ?_
    have hs : Ioo (0 : ℝ) 2 ⊆ Function.support (fun z : ℝ => max 1 |1 - z| - |1 - z|) := by
      intro z hz
      have hlt : |1 - z| < 1 := (abs_lt).mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      change max 1 |1 - z| - |1 - z| ≠ 0
      rw [max_eq_left hlt.le]
      exact (sub_pos.mpr hlt).ne'
    have hp : 0 < μ (Ioo (0 : ℝ) 2) := by
      apply pos_iff_ne_zero.mpr
      intro hzero
      have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num) hzero
      rw [Real.volume_Ioo] at hv
      norm_num at hv
    exact hp.trans_le (measure_mono hs)
  have hj (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
      smoothedGauge (1 + δ) - smoothedGauge 1 = e := by
    have h1 : 1 ≤ (1 : ℝ) + δ := by linarith
    have h2 : (1 : ℝ) + δ ≤ 2 := by linarith
    have h3 : 1 < (1 : ℝ) + δ := by linarith
    have hmax (z : ℝ) : max 0 |1 - z| = |1 - z| := max_eq_right (abs_nonneg _)
    simp only [smoothedGauge, pathSup _ _ h1 h2, pathSup 1 _ le_rfl (by norm_num),
      h3, if_true, lt_irrefl, if_false, hmax]
    convert heq using 1 <;> ring
  refine ⟨?_, e, he, rfl, hj⟩
  intro h
  obtain ⟨r, hr, hdist⟩ := Metric.continuousAt_iff.mp h e he
  let δ : ℝ := min r 1 / 2
  have hmin : 0 < min r (1 : ℝ) := lt_min hr zero_lt_one
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith [min_le_right r (1 : ℝ)]
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r (1 : ℝ)]
  have hd : dist (1 + δ) (1 : ℝ) < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact hδr
  have hh := hdist hd
  rw [Real.dist_eq, hj δ hδ hδ1, abs_of_pos he] at hh
  exact (lt_irrefl e) hh
