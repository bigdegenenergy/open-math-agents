import OMAReductions.R_mo_322271_R2

-- Credit: @bigdegenenergy for the family and its three representations.

private theorem square_mod_two (a : ℕ) : a ^ 2 % 2 = a % 2 := by
  rw [Nat.pow_mod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_mo_322271_R2.H1 := by
  intro k t hk
  dsimp only
  have heven : (12 * k + 26 * t) % 2 = 0 := by omega
  have hprod : (25 * k ^ 2) % 2 = 1 := by
    rw [Nat.mul_mod, square_mod_two, hk]
  have hn : (25 * k ^ 2 + (12 * k + 26 * t) ^ 2) % 2 = 1 := by
    rw [Nat.add_mod, hprod, square_mod_two, heven]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨3 * k, 4 * k, 12 * k + 26 * t, by omega, by omega, by ring, ?_⟩
    change (3 * k) % 2 = _
    rw [hn]
    omega
  · refine ⟨0, 5 * k, 12 * k + 26 * t, by omega, by omega, by ring, ?_⟩
    change (5 * k) % 2 = _
    rw [hn]
    omega
  · refine ⟨6 * t, 8 * t, 13 * k + 24 * t, by omega, by omega, by ring, ?_⟩
    change (13 * k + 24 * t) % 2 = _
    rw [hn]
    omega
