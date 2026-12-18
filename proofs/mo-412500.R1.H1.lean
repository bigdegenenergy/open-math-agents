import OMAReductions.R_mo_412500_R1

open OMA.S_mo_412500 (sigma)

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_412500_R1.H1 := by
  intro a hcop hperfect
  have hconvert (n : ℕ) : ArithmeticFunction.sigma 1 n = sigma n :=
    ArithmeticFunction.sigma_one_apply n
  have hmul : sigma (5 * a ^ 2) = sigma 5 * sigma (a ^ 2) := by
    simpa only [hconvert] using
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
        (hcop.pow_right 2)
  have hfive : sigma 5 = 6 := by
    rw [← hconvert]
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 5))
  rw [hmul, hfive] at hperfect
  have heq : 3 * sigma (a ^ 2) = 5 * a ^ 2 := by omega
  have hprod : 3 ∣ 5 * a ^ 2 := ⟨sigma (a ^ 2), by rw [← heq]⟩
  have hthree : Nat.Prime 3 := by decide
  have ha : 3 ∣ a := by
    rcases hthree.dvd_mul.mp hprod with h | h
    · norm_num at h
    · exact hthree.dvd_of_dvd_pow h
  obtain ⟨b, hb⟩ := ha
  have hval : sigma (a ^ 2) = 3 * (5 * b ^ 2) := by
    have hsq : 5 * a ^ 2 = 3 * (3 * (5 * b ^ 2)) := by rw [hb]; ring
    omega
  have hg : 3 ∣ Nat.gcd (sigma 5) (sigma (a ^ 2)) :=
    Nat.dvd_gcd (by rw [hfive]; decide) ⟨5 * b ^ 2, hval⟩
  have hpos : 0 < Nat.gcd (sigma 5) (sigma (a ^ 2)) := by
    rw [hfive]
    exact Nat.gcd_pos_of_pos_left _ (by decide)
  exact lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd hpos hg)
