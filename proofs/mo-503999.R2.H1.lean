import OMAReductions.R_mo_503999_R2

/- Credit to @bigdegenenergy for the even/odd digit-length reduction. -/

theorem OMA.solution : OMA.R_mo_503999_R2.H1 := by
  unfold OMA.R_mo_503999_R2.H1
  intro i
  dsimp only
  intro he hp
  have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp) he
  have index_of_eleven (j : ℕ) (hj : 11 ∣ Nat.nth Nat.Prime j) : j = 4 := by
    have h_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_eleven (Nat.prime_nth_prime j)).mp hj
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
      (h_eq.symm.trans Nat.nth_prime_four_eq_eleven.symm)
  have hi : i = 2 ∨ i = 3 ∨ i = 4 := by
    rcases Nat.prime_eleven.dvd_or_dvd hd with hab | hc
    · rcases Nat.prime_eleven.dvd_or_dvd hab with ha | hb
      · exact Or.inr (Or.inr (index_of_eleven i ha))
      · have h := index_of_eleven (i + 1) hb
        exact Or.inr (Or.inl (by omega))
    · have h := index_of_eleven (i + 2) hc
      exact Or.inl (by omega)
  have hfive : Nat.nth Nat.Prime 5 = 13 := by
    rw [← (by decide : Nat.count Nat.Prime 13 = 5)]
    exact Nat.nth_count (by decide : Nat.Prime 13)
  have hsix : Nat.nth Nat.Prime 6 = 17 := by
    rw [← (by decide : Nat.count Nat.Prime 17 = 6)]
    exact Nat.nth_count (by decide : Nat.Prime 17)
  rcases hi with rfl | rfl | rfl
  · rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven] at hp
    exact ((by decide : ¬ (Nat.digits 10 385).reverse = Nat.digits 10 385) hp).elim
  · rw [Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, hfive]
  · rw [Nat.nth_prime_four_eq_eleven, hfive, hsix] at hp
    exact ((by decide : ¬ (Nat.digits 10 2431).reverse = Nat.digits 10 2431) hp).elim
