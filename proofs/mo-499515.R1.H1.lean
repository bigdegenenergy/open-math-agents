import OMAReductions.R_mo_499515_R1

/- Credit: @bigdegenenergy. -/

open scoped Pointwise

theorem OMA.solution : OMA.R_mo_499515_R1.H1 := by
  intro G _ _ S hS hExpansion K ε _ hε
  obtain ⟨δ, hδ, hExpand⟩ := hExpansion
  have hfactor : 1 < 1 + δ := lt_add_of_pos_right _ hδ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K hfactor
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((k : ℝ) / ε)
  have iterate (n j : ℕ) :
      (1 + δ) ^ j * ((S ^ n).card : ℝ) ≤ ((S ^ (n + j)).card : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
        change (1 + δ) ^ (j + 1) * ((S ^ n).card : ℝ) ≤
          ((S ^ (n + (j + 1))).card : ℝ)
        rw [← Nat.add_assoc, pow_succ S, pow_succ' (1 + δ), mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (le_trans zero_le_one hfactor.le)).trans
          (hExpand (S ^ (n + j)))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hkn : (k : ℝ) ≤ ε * (n : ℝ) := by
    have hb : (k : ℝ) / ε < (n : ℝ) :=
      hn₀.trans_le (Nat.cast_le.mpr hn)
    simpa only [mul_comm] using ((div_lt_iff₀ hε).mp hb).le
  have hradius : n + k ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add, add_mul, one_mul]
    exact add_le_add (le_refl (n : ℝ)) hkn
  calc
    K * ((S ^ n).card : ℝ) ≤ (1 + δ) ^ k * ((S ^ n).card : ℝ) :=
      mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)
    _ ≤ ((S ^ (n + k)).card : ℝ) := iterate n k
    _ ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.pow_subset_pow_right hS hradius))
