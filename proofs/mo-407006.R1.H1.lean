import OMAReductions.R_mo_407006_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_407006_R1.H1 := by
  intro δ hδ hδ₂ f hf hfib
  let a : Set.Icc (-1 : ℝ) 1 := ⟨-1, by constructor <;> norm_num⟩
  let b : Set.Icc (-1 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  have hab : f a ≠ f b := by
    intro he
    have hd := hfib a b he
    change dist (-1 : ℝ) 1 ≤ δ at hd
    rw [Real.dist_eq] at hd
    norm_num at hd
    linarith
  obtain ⟨c, hc, hab'⟩ : ∃ c : ℝ, c ≠ 0 ∧ c * f a < c * f b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa using neg_lt_neg h⟩
  refine ⟨c, hc, ?_⟩
  intro x y hxy
  have bounds (z : Set.Icc (-1 : ℝ) 1) (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
      (t : unitInterval) : (1 - (t : ℝ)) * (z : ℝ) + (t : ℝ) * s ∈ Set.Icc (-1 : ℝ) 1 := by
    have ht := t.property
    have hz := z.property
    have hnon : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht.2
    constructor
    · nlinarith only [mul_nonneg hnon (sub_nonneg.mpr hz.1),
        mul_nonneg ht.1 (sub_nonneg.mpr hs.1)]
    · nlinarith only [mul_nonneg hnon (sub_nonneg.mpr hz.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hs.2)]
  let X (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
    ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (-1), bounds x (-1) a.property t⟩
  let Y (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
    ⟨(1 - (t : ℝ)) * (y : ℝ) + (t : ℝ) * 1, bounds y 1 b.property t⟩
  have hX : Continuous X := by
    apply Continuous.subtype_mk
    fun_prop
  have hY : Continuous Y := by
    apply Continuous.subtype_mk
    fun_prop
  let g (t : unitInterval) := c * f (Y t) - c * f (X t)
  have hg : Continuous g :=
    (continuous_const.mul (hf.comp hY)).sub (continuous_const.mul (hf.comp hX))
  have hne (t : unitInterval) : g t ≠ 0 := by
    intro he
    have hgap : δ < (Y t : ℝ) - (X t : ℝ) := by
      have hd : 0 ≤ 2 - ((y : ℝ) - (x : ℝ)) := by
        linarith [x.property.1, y.property.2]
      change δ < ((1 - (t : ℝ)) * (y : ℝ) + (t : ℝ) * 1) -
        ((1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (-1))
      nlinarith only [hxy, mul_nonneg t.property.1 hd]
    have hEq : f (X t) = f (Y t) := by
      change c * f (Y t) - c * f (X t) = 0 at he
      exact (mul_left_cancel₀ hc (sub_eq_zero.mp he)).symm
    have hdist := hfib (X t) (Y t) hEq
    change dist (X t : ℝ) (Y t : ℝ) ≤ δ at hdist
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hdist
    linarith
  have hX₀ : X 0 = x := Subtype.ext (by simp [X])
  have hY₀ : Y 0 = y := Subtype.ext (by simp [Y])
  have hX₁ : X 1 = a := Subtype.ext (by simp [X, a])
  have hY₁ : Y 1 = b := Subtype.ext (by simp [Y, b])
  have hg₁ : 0 < g 1 := by
    simpa only [g, hX₁, hY₁, sub_pos] using hab'
  have hg₀ : 0 < g 0 := by
    by_contra! h
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hg
      (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨h, hg₁.le⟩)
    exact hne t ht
  simpa only [g, hX₀, hY₀, sub_pos] using hg₀
