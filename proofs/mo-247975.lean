import OMAStatements.S_mo_247975

open OMA.S_mo_247975

theorem OMA.solution : type_of% @OMA.S_mo_247975.main := by
  intro Φ h₁ h₂ hc₁ hc₂ H
  have hz : (0 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have ho : (1 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hne : h₂ 0 ≠ h₂ 1 := by
    intro he
    have a := H 1 ho 0 hz
    have b := H 1 ho 1 ho
    rw [he] at a
    linarith
  let m := (h₂ 0 + h₂ 1) / 2
  let r := |h₂ 1 - h₂ 0| / 2
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (by norm_num)
  have hin : ∀ t : ℝ, |t - m| < r → t ∈ Set.uIcc (h₂ 0) (h₂ 1) := by
    intro t ht
    have ht' := abs_lt.mp ht
    rcases lt_or_gt_of_ne hne with ha | ha
    · apply Set.mem_uIcc_of_le <;> dsimp [m, r] at ht' <;>
        rw [abs_of_nonneg (sub_nonneg.mpr ha.le)] at ht' <;> linarith
    · apply Set.mem_uIcc_of_ge <;> dsimp [m, r] at ht' <;>
        rw [abs_of_nonpos (sub_nonpos.mpr ha.le)] at ht' <;> linarith
  have iv : Set.uIcc (h₂ 0) (h₂ 1) ⊆ h₂ '' Set.Icc (0:ℝ) 1 := by
    rw [← Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hc₂ ⊢
    exact intermediate_value_uIcc hc₂
  obtain ⟨y, hy, hym⟩ := iv (hin m (by simpa using hr))
  have hyp : 0 < y := by
    apply lt_of_le_of_ne hy.1
    intro he
    rw [← he] at hym
    dsimp [m] at hym
    exact hne (by linarith)
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousOn_iff.mp hc₁ 0 hz r hr
  let x : ℝ := min (δ / 2) 1
  have hxp : 0 < x := lt_min (by linarith) (by norm_num)
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨hxp.le, min_le_right _ _⟩
  have hclose : |h₁ x - h₁ 0| < r := by
    have hd' : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hxp]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have := hδ x hx hd'
    simpa [Real.dist_eq] using this
  obtain ⟨z, hz', hze⟩ := iv (hin (h₁ x - h₁ 0 + m) (by
    convert hclose using 1 <;> ring))
  have a := H 0 hz z hz'
  have b := H x hx y hy
  have he : h₁ 0 + h₂ z = h₁ x + h₂ y := by rw [hze, hym]; ring
  rw [he, zero_mul] at a
  linarith [mul_pos hxp hyp]
