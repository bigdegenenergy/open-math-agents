import OMAReductions.R_mo_111422_R2

-- Credit: @bigdegenenergy for the local order obstruction.
theorem OMA.solution : OMA.R_mo_111422_R2.H1 := by
  intro p q hp hq hdiv hnd y hy
  letI : Fact q.Prime := ⟨hq⟩
  have hpos : 1 ≤ (2 : ℕ) ^ p := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have htwo : (2 : ZMod q) ^ p = 1 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) (Nat.sub_add_cancel hpos)
    simpa [hz] using hc.symm
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have heq : (1 : ZMod q) + 1 = 1 + 0 := by
      simpa only [one_add_one_eq_two, add_zero] using h
    exact one_ne_zero (add_left_cancel heq)
  have hypp : y ^ (p ^ 2) = 1 := by
    rw [pow_two, pow_mul, hy, htwo]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at hypp
    exact zero_ne_one hypp
  obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hypp)
  have hk2 : k = 2 := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    have hd : orderOf y ∣ p := by
      rcases hk01 with h0 | h1
      · rw [hord, h0, pow_zero]
        exact one_dvd p
      · rw [hord, h1, pow_one]
    exact hne (hy.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  exact hnd (by simpa only [hord, hk2] using (ZMod.orderOf_dvd_card_sub_one hy0))
