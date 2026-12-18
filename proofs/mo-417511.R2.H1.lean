import OMAReductions.R_mo_417511_R2

-- Credit: @bigdegenenergy.

private lemma even_totient_bound (k : ℕ) : (2 * k).totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk]
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨j, rfl⟩ := he.two_dvd
      have hj : j < 2 * j := by omega
      rw [Nat.totient_two_mul_of_even he]
      have h := ih j hj
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le k

theorem OMA.solution : OMA.R_mo_417511_R2.H1 := by
  intro n hn he hnp
  obtain ⟨k, rfl⟩ := he.two_dvd
  obtain ⟨q, hq, hkq, hqn⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  refine ⟨q, hq, lt_of_le_of_ne hqn (fun e => hnp (e ▸ hq)), ?_⟩
  rw [Nat.totient_prime hq]
  exact (even_totient_bound k).trans (by omega)
