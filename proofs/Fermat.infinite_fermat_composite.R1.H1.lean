import OMAReductions.R_Fermat_infinite_fermat_composite_R1

-- Converse of Pepin's test: if F_n is prime (n ≥ 1) then F_n ≡ 1 mod 4 and F_n ≡ 2 mod 3,
-- so by quadratic reciprocity 3 is a non-residue mod F_n, and Euler's criterion gives
-- 3 ^ ((F_n - 1) / 2) = -1.
theorem OMA.solution : OMA.R_Fermat_infinite_fermat_composite_R1.H1 := by
  intro n hn hp
  have hFdef : Nat.fermatNumber n = 2 ^ (2 ^ n) + 1 := rfl
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpow : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hhalf : Nat.fermatNumber n / 2 = 2 ^ (2 ^ n - 1) := by
    rw [hFdef, hpow]
    omega
  have h4 : Nat.fermatNumber n % 4 = 1 := by
    have hd : 2 ^ 2 ∣ 2 ^ (2 ^ n) := Nat.pow_dvd_pow 2 h2n
    rw [hFdef]
    norm_num at hd
    omega
  have h3 : Nat.fermatNumber n % 3 = 2 := by
    have hm : 2 ^ (2 ^ n) % 3 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ', pow_mul, Nat.pow_mod]
      norm_num
    rw [hFdef]
    omega
  have : Fact (Nat.fermatNumber n).Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hqr := legendreSym.quadratic_reciprocity_one_mod_four
    (p := Nat.fermatNumber n) (q := 3) h4 (by norm_num)
  have h32 : legendreSym 3 2 = -1 := by
    rw [legendreSym.at_two (by norm_num)]
    first
      | rfl
      | decide
      | simp [ZMod.χ₈_nat_eq_if_mod_eight]
  have hl3 : legendreSym 3 ((Nat.fermatNumber n : ℕ) : ℤ) = -1 := by
    rw [legendreSym.mod 3]
    have hz : ((Nat.fermatNumber n : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h3
      push_cast at this ⊢
      omega
    rw [hz]
    exact h32
  have hF3 : legendreSym (Nat.fermatNumber n) 3 = -1 := by
    have h := hqr.symm.trans hl3
    simpa using h
  have heul := legendreSym.eq_pow (Nat.fermatNumber n) 3
  rw [hF3, hhalf] at heul
  push_cast at heul
  exact heul.symm
