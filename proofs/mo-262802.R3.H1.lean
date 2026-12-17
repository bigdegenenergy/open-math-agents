import OMAReductions.R_mo_262802_R3

-- Credit: @bigdegenenergy.

private theorem exclude_common_exponent {k x y z b c : ℕ}
    (hk : FermatLastTheoremFor k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hb : k ∣ b) (hc : k ∣ c) : x ^ (b + c) + y ^ b ≠ z ^ c := by
  obtain ⟨i, rfl⟩ := hb
  obtain ⟨j, rfl⟩ := hc
  intro h
  apply hk (x ^ (i + j)) (y ^ i) (z ^ j)
    (pow_ne_zero _ (ne_of_gt hx)) (pow_ne_zero _ (ne_of_gt hy))
    (pow_ne_zero _ (ne_of_gt hz))
  rw [← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm (i + j) k, mul_comm i k, mul_comm j k, Nat.mul_add]
  exact h

theorem OMA.solution : OMA.R_mo_262802_R3.H1 := by
  intro x y z b c hx hy hz h
  rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · exact exclude_common_exponent fermatLastTheoremThree hx hy hz hb hc
  · exact exclude_common_exponent fermatLastTheoremFour hx hy hz hb hc
