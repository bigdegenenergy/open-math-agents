import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

open OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp₂ hq hdiv
  letI : Fact q.Prime := ⟨hq⟩
  have hq₂ : q ≠ 2 := by
    intro heq
    rw [heq] at hdiv
    obtain ⟨k, hk⟩ := mersenne_odd.mpr hp.ne_zero
    omega
  have hcast : (mersenne p : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hpowNat : mersenne p + 1 = 2 ^ p := by
    change 2 ^ p - 1 + 1 = 2 ^ p
    have hpos : 0 < (2 : ℕ) ^ p := by positivity
    exact Nat.sub_add_cancel hpos
  have hpow : (2 : ZMod q) ^ p = 1 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hcast, zero_add]
      using (congrArg (fun n : ℕ => (n : ZMod q)) hpowNat).symm
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    simp [h, hp.ne_zero] at hpow
  have horder : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
    · have heq := orderOf_eq_one_iff.mp h
      have hone : (1 : ZMod q) = 0 := calc
        (1 : ZMod q) = 2 - 1 := by ring
        _ = 0 := by rw [heq, sub_self]
      exact (one_ne_zero hone).elim
    · exact h
  have hpdiv : p ∣ q - 1 := by
    rw [← horder]
    exact ZMod.orderOf_dvd_card_sub_one htwo
  have hqmin := hq.two_le
  have h₂div : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq.eq_two_or_odd'.resolve_left hq₂
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 p :=
    Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left hp₂)
  have hd := hcop.mul_dvd_of_dvd_of_dvd h₂div hpdiv
  exact ⟨hd, by
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hd
    omega⟩
