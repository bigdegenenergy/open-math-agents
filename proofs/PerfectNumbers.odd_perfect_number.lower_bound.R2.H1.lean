import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @bigdegenenergy
open ArithmeticFunction

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2.H1 := by
  intro n hn h3 h9 hp
  obtain ⟨m, rfl⟩ := h3
  have hcop : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rintro ⟨k, rfl⟩
    exact h9 ⟨k, by ring⟩)
  have hσ3 : sigma 1 3 = 4 := by
    simpa [Finset.sum_range_succ] using
      (sigma_one_apply_prime_pow (i := 1) Nat.prime_three)
  have hnpos : 0 < 3 * m := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hσ : sigma 1 (3 * m) = 2 * (3 * m) := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hnpos).mp hp
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσ3] at hσ
  obtain ⟨k, hk⟩ := hn
  omega
