import OMAReductions.R_Erdos402_erdos_402_variants_equality_R3

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R3.H1 := by
  intro A hzero hne hbound hcop
  obtain ⟨b, hb, hcop⟩ := hcop
  have hcard : (0 : ℚ) < (A.card : ℚ) := by
    exact_mod_cast (Finset.card_pos.mpr hne)
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have hle := hbound a ha b hb
    have hg : a.gcd b = 1 := hcop a ha
    rw [hg, Nat.cast_one] at hle
    have hle' : (a : ℚ) ≤ (A.card : ℚ) := by
      simpa only [one_mul] using (div_le_iff₀ hcard).mp hle
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun e => hzero (e ▸ ha)), by
      exact_mod_cast hle'⟩
  · simp [Nat.card_Icc]
