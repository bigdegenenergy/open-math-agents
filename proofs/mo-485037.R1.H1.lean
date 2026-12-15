import OMAReductions.R_mo_485037_R1

-- Credit: @bigdegenenergy

-- Two consecutive residues determine all subsequent residues by the recurrence.
private theorem fib_four_period (a : ℕ) :
    Nat.fib (a + 6) % 4 = Nat.fib a % 4 ∧
    Nat.fib (a + 6 + 1) % 4 = Nat.fib (a + 1) % 4 := by
  induction a with
  | zero => decide
  | succ a ih =>
    obtain ⟨h₀, h₁⟩ := ih
    refine ⟨?_, ?_⟩
    · simpa only [Nat.succ_eq_add_one, show a + 1 + 6 = a + 6 + 1 by omega] using h₁
    · change Nat.fib (a + 1 + 6 + 1) % 4 = Nat.fib (a + 2) % 4
      rw [show a + 1 + 6 + 1 = (a + 6) + 2 by omega]
      rw [@Nat.fib_add_two (a + 6), @Nat.fib_add_two a]
      rw [Nat.add_mod (Nat.fib (a + 6)), Nat.add_mod (Nat.fib a), h₀, h₁]

private theorem fib_four_reduce (a : ℕ) :
    Nat.fib a % 4 = Nat.fib (a % 6) % 4 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < 6
    · rw [Nat.mod_eq_of_lt ha]
    · calc
        Nat.fib a % 4 = Nat.fib (a - 6) % 4 := by
          simpa only [Nat.sub_add_cancel (show 6 ≤ a by omega)] using
            (fib_four_period (a - 6)).1
        _ = Nat.fib ((a - 6) % 6) % 4 := ih (a - 6) (by omega)
        _ = Nat.fib (a % 6) % 4 := by rw [show (a - 6) % 6 = a % 6 by omega]

private theorem fib_product_four (a b : ℕ) (ha : a % 6 = 3) (hb : b % 3 ≠ 0) :
    (Nat.fib a * Nat.fib b) % 4 = 2 := by
  rw [Nat.mul_mod, fib_four_reduce a, fib_four_reduce b, ha]
  have hr : b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 4 ∨ b % 6 = 5 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_mo_485037_R1.H1 := by
  intro m n h
  have hmod : (Nat.fib m * Nat.fib n) % 4 = 2 := by
    rcases h with ⟨hm, hn⟩ | ⟨hn, hm⟩
    · exact fib_product_four m n hm hn
    · rw [Nat.mul_comm]
      exact fib_product_four n m hn hm
  rintro ⟨k, e, _, he, hk⟩
  rw [hk] at hmod
  have htwo : 2 ∣ k ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  have hbase : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow htwo
  have hfour : 4 ∣ k ^ e := pow_dvd_pow_of_dvd_of_le hbase he
  have hz := Nat.mod_eq_zero_of_dvd hfour
  omega
