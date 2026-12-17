import OMAReductions.R_oeis_a239546_R1
import Mathlib

/-!
Even perfect numbers: by Euler's half of the Euclid–Euler theorem, an even perfect `m` equals
`2 ^ k * M` with `M = 2 ^ (k + 1) - 1` prime and `k ≠ 0`. Its prime factors are `{2, M}`, with
sum `M + 2`.

The Euler argument below is the Mathlib Archive proof (Theorem 70 of the 100 theorems,
`Archive/Wiedijk100Theorems/PerfectNumbers.lean`, © 2020 Aaron Anderson, Apache 2.0),
placed in a private namespace because the Archive is not importable.
-/

namespace OMA.E239546

namespace Nat

open ArithmeticFunction Finset

open scoped sigma

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem ne_zero_of_prime_mersenne (k : ℕ) (pr : (mersenne (k + 1)).Prime) : k ≠ 0 := by
  intro H
  simp [H, mersenne, Nat.not_prime_one] at pr

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

/-- **Perfect Number Theorem**: Euler's theorem that even perfect numbers can be factored as a
  power of two times a Mersenne prime. -/
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

end Nat

end OMA.E239546

open OMA.E239546.Nat in
theorem OMA.solution : OMA.R_oeis_a239546_R1.H1 := by
  intro m hm he
  obtain ⟨hpos, hsum⟩ := hm
  have hperf : Nat.Perfect m :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mpr (by simpa using hsum)
  obtain ⟨k, hpr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hperf
  have hk : k ≠ 0 := ne_zero_of_prime_mersenne k hpr
  refine ⟨mersenne (k + 1), ⟨hpr, k + 1, rfl⟩, ?_⟩
  have h2M : (2 : ℕ) ≠ mersenne (k + 1) := by
    intro h
    unfold mersenne at h
    have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.primeFactors_mul (pow_ne_zero _ two_ne_zero) hpr.ne_zero,
    Nat.primeFactors_prime_pow hk Nat.prime_two, hpr.primeFactors,
    Finset.sum_union (Finset.disjoint_singleton.mpr h2M), Finset.sum_singleton,
    Finset.sum_singleton]
  simp only [id_eq]
  ring
