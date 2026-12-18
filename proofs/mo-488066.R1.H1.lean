import OMAReductions.R_mo_488066_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_488066_R1.H1 := by
  intro a b
  rintro ⟨q, hq⟩ h
  have hc : (dist a b ^ 2) ^ 3 = ((4 : ℤ) : ℝ) := by
    calc
      (dist a b ^ 2) ^ 3 = (dist a b ^ 3) ^ 2 := by ring
      _ = ((4 : ℤ) : ℝ) := by norm_num [h]
  have hi : Irrational (dist a b ^ 2) := by
    refine irrational_nrt_of_notint_nrt 3 4 hc ?_ (by decide)
    rintro ⟨m, hm⟩
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := hm ▸ sq_nonneg (dist a b)
    rw [hm] at hc
    rcases le_or_gt m 1 with hm1 | hm1
    · have hm1' : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
      have hb := pow_le_pow_left₀ hm0 hm1' 3
      norm_num [hc] at hb
    · have hm2 : (2 : ℤ) ≤ m := by omega
      have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm2' 3
      norm_num [hc] at hb
  exact hi ⟨q, hq⟩
