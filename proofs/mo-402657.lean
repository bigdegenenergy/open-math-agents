import OMAStatements.S_mo_402657
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

open OMA.S_mo_402657
open ArithmeticFunction

namespace OMA.P_mo_402657

lemma f_zero_of {n : ℕ}
    (h : ∀ d ∈ n.divisors, Squarefree d → Squarefree (n / d) → d = n / d) :
    f n = 0 := by
  classical
  unfold f
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro d hd
  by_cases ha : Squarefree d
  · by_cases hb : Squarefree (n / d)
    · have he : (d : ℝ) = ((n / d : ℕ) : ℝ) := congrArg (fun t : ℕ => (t : ℝ)) (h d hd ha hb)
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [← he, div_self hd0, Real.log_one, abs_zero, mul_zero]
    · simp [moebius_eq_zero_of_not_squarefree hb]
  · simp [moebius_eq_zero_of_not_squarefree ha]

lemma factorization_divisor {n d : ℕ} (hd : d ∈ n.divisors)
    (ha : Squarefree d) (hb : Squarefree (n / d)) (p : ℕ) :
    n.factorization p = d.factorization p + (n / d).factorization p := by
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h := congrArg (fun t : ℕ => t.factorization p) hm
  simpa only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply] using h.symm

end OMA.P_mo_402657

open OMA.P_mo_402657

theorem OMA.solution : type_of% @OMA.S_mo_402657.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p hp hn
    apply f_zero_of
    intro d hd ha hb
    have h3 := (hp.pow_dvd_iff_le_factorization (Nat.ne_zero_of_mem_divisors hd)).1 hn
    have he := factorization_divisor hd ha hb p
    have h1 := ha.natFactorization_le_one p
    have h2 := hb.natFactorization_le_one p
    omega
  · intro k _
    apply f_zero_of
    intro d hd ha hb
    apply Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero
    intro p
    have he := factorization_divisor hd ha hb p
    rw [Nat.factorization_pow, two_nsmul, Finsupp.add_apply] at he
    have h1 := ha.natFactorization_le_one p
    have h2 := hb.natFactorization_le_one p
    omega
  · intro p hp
    classical
    have hne : 1 ∉ ({p} : Finset ℕ) := by simpa using hp.ne_one.symm
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [f, hp.divisors, Finset.sum_insert hne, Finset.sum_singleton]
    simp only [Nat.div_one, Nat.div_self hp.pos, Nat.cast_one, div_one, one_div,
      Real.log_inv, abs_neg, abs_of_nonneg hlog, moebius_apply_one, moebius_apply_prime hp,
      Int.cast_one, Int.cast_neg, one_mul, mul_one]
    ring
