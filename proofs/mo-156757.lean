import OMAStatements.S_mo_156757

open OMA.S_mo_156757

theorem OMA.solution : type_of% @OMA.S_mo_156757.main := by
  intro X E _ _ _ f hf r hr Z
  constructor
  · rintro ⟨g, hg, hzero, b, hb, hbr, hbound⟩
    let c := (b + r) / 2
    have hbc : b < c := by dsimp [c]; linarith
    have hcr : c < r := by dsimp [c]; linarith
    have hden : 0 < c - b := sub_pos.mpr hbc
    let t (x : X) : ℝ := max 0 (min 1 ((c - ‖f x‖) / (c - b)))
    let h (x : X) := f x + t x • (g x - f x)
    have ht : Continuous t :=
      continuous_const.max
        (continuous_const.min ((continuous_const.sub hf.norm).div_const (c - b)))
    have hclose (x : X) : ‖h x - f x‖ ≤ b := by
      have heq : h x - f x = t x • (g x - f x) := by dsimp [h]; abel
      have ht0 : 0 ≤ t x := le_max_left _ _
      have ht1 : t x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc
        t x * ‖g x - f x‖ ≤ t x * b := mul_le_mul_of_nonneg_left (hbound x) ht0
        _ ≤ b := by simpa using mul_le_mul_of_nonneg_right ht1 hb
    refine ⟨c, lt_of_le_of_lt hb hbc, hcr, h, hf.add (ht.smul (hg.sub hf)), ?_, ?_⟩
    · intro x
      by_cases hx : ‖f x‖ ≤ b
      · have htEq : t x = 1 := by
          have hq : 1 ≤ (c - ‖f x‖) / (c - b) := by
            apply (le_div_iff₀ hden).2
            linarith
          simp [t, min_eq_left hq]
        have hhEq : h x = g x := by
          change f x + t x • (g x - f x) = g x
          rw [htEq, one_smul]
          abel
        rw [hhEq, hzero]
      · constructor
        · intro hz
          have hbad : ‖f x‖ ≤ b := by simpa [hz] using hclose x
          exact (hx hbad).elim
        · intro hxZ
          have hbad : ‖f x‖ ≤ b := by simpa [(hzero x).2 hxZ] using hbound x
          exact (hx hbad).elim
    · intro x hx
      have htEq : t x = 0 := by
        have hq : (c - ‖f x‖) / (c - b) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hden.le
        exact max_eq_left ((min_le_right _ _).trans hq)
      simp [h, htEq]
  · rintro ⟨c, hc, hcr, h, hh, hzero, hagree⟩
    let δ := (r - c) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let n (x : X) := ‖h x - f x‖
    let t (x : X) : ℝ := δ / (δ + n x)
    have hden (x : X) : 0 < δ + n x := add_pos_of_pos_of_nonneg hδ (norm_nonneg _)
    have ht (x : X) : 0 < t x := div_pos hδ (hden x)
    have ht1 (x : X) : t x ≤ 1 := by
      apply (div_le_iff₀ (hden x)).2
      have hn : 0 ≤ n x := norm_nonneg _
      linarith
    have hcont : Continuous t :=
      continuous_const.div (continuous_const.add (hh.sub hf).norm) fun x => (hden x).ne'
    refine ⟨fun x => t x • h x, hcont.smul hh, ?_, c + δ, by linarith, ?_, ?_⟩
    · intro x
      rw [smul_eq_zero_iff_right (ht x).ne', hzero]
    · dsimp [δ]
      linarith
    · intro x
      change ‖t x • h x - f x‖ ≤ c + δ
      by_cases hx : c ≤ ‖f x‖
      · have heq := hagree x hx
        have htEq : t x = 1 := by simp [t, n, heq, hδ.ne']
        rw [htEq, one_smul, heq, sub_self, norm_zero]
        linarith
      · have hmul : t x * (δ + n x) = δ := div_mul_cancel₀ _ (hden x).ne'
        have htn : t x * n x ≤ δ := by nlinarith [mul_nonneg (ht x).le hδ.le]
        have heq : t x • h x - f x = t x • (h x - f x) + (t x - 1) • f x := by
          rw [smul_sub, sub_smul, one_smul]
          abel
        have htnorm : ‖t x • (h x - f x)‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht x)]
          exact htn
        have hfnorm : ‖(t x - 1) • f x‖ ≤ c := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (ht1 x)),
            neg_sub]
          calc
            (1 - t x) * ‖f x‖ ≤ 1 * ‖f x‖ :=
              mul_le_mul_of_nonneg_right (by linarith [ht x]) (norm_nonneg _)
            _ ≤ c := by simpa using (lt_of_not_ge hx).le
        rw [heq]
        exact (norm_add_le _ _).trans (by linarith)
