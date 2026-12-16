import FormalConjectures.ErdosProblems.«470»
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties

/-!
# Erdős 470: reduction by the number of distinct prime factors

The case of at most two distinct prime factors follows from deficiency.
The finite bound for the complementary case remains a hypothesis.

Credit: @bigdegenenergy
-/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2

open scoped BigOperators

-- If the base is at least m+1, the geometric sum is at most (m+1)/m
-- times its last term (for m > 0). Work with the denominator cleared.
private theorem geom_bound (p m a : ℕ) (hp : m + 1 ≤ p) :
    m * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ (m + 1) * p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    calc
      _ ≤ (m + 1) * p ^ a + m * p ^ (a + 1) := Nat.add_le_add_right ih _
      _ ≤ p ^ (a + 1) + m * p ^ (a + 1) := by
        apply Nat.add_le_add_right
        rw [pow_succ, mul_comm (p ^ a) p]
        exact Nat.mul_le_mul_right _ hp
      _ = _ := by ring

private theorem deficient_of_odd_card_le_two (n : ℕ) (hn : Odd n)
    (hc : n.primeFactors.card ≤ 2) : n.Deficient := by
  have hnpos : 0 < n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  have hprod := Nat.prod_primeFactors_pow_factorization hn0
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 by omega) with h0 | h1 | h2
  · have hempty := Finset.card_eq_zero.mp h0
    have hnone : n = 1 := by simpa [hempty] using hprod
    rw [hnone]
    simpa using (Nat.prime_two.deficient_pow (m := 0))
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpmem : p ∈ n.primeFactors := by simp [hp]
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    rw [hp, Finset.prod_singleton] at hprod
    exact (congrArg Nat.Deficient hprod).mpr hpprime.deficient_pow
  · obtain ⟨p, q, hpq, hpair⟩ :
        ∃ p q : ℕ, p < q ∧ n.primeFactors = {p, q} := by
      obtain ⟨p, q, hne, heq⟩ := Finset.card_eq_two.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨p, q, hlt, heq⟩
      · exact ⟨q, p, hgt, heq.trans (Finset.pair_comm p q)⟩
    have hp : p ∈ n.primeFactors := by simp [hpair]
    have hq : q ∈ n.primeFactors := by simp [hpair]
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp3 : 3 ≤ p := by
      have hne := hn.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hq5 : 5 ≤ q := by
      obtain ⟨k, hk⟩ := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
      omega
    -- The smaller prime contributes at most 3/2 to the abundancy index,
    -- and the larger at most 5/4. Their product is 15/8 < 2.
    have hpSum := geom_bound p 2 (n.factorization p) hp3
    have hqSum := geom_bound q 4 (n.factorization q) hq5
    have hs := Nat.sum_divisors hn0
    rw [hpair, Finset.prod_pair hpq.ne] at hs hprod
    have hbound : 8 * (∑ d ∈ n.divisors, d) ≤ 15 * n := by
      rw [hs]
      calc
        _ = (2 * (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)) *
            (4 * (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i)) := by ring
        _ ≤ (2 + 1) * p ^ n.factorization p *
            ((4 + 1) * q ^ n.factorization q) := Nat.mul_le_mul hpSum hqSum
        _ = 15 * (p ^ n.factorization p * q ^ n.factorization q) := by ring
        _ = 15 * n := congrArg (fun x => 15 * x) hprod.symm
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hbound
    unfold Nat.Deficient
    omega

/-- Odd numbers supported on at most two primes are not weird, without a size bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card ≤ 2 → ¬n.Weird

/-- The part of Fang's bound left over after excluding the small prime supports. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 10 ^ 21 → Odd n → 3 ≤ n.primeFactors.card → ¬n.Weird

/-- The first step is proved; the three-or-more-prime case is not needed here. -/
theorem h1_proved : H1 := by
  intro n hn hc hw
  have hd := deficient_of_odd_card_le_two n hn hc
  have ha := hw.1
  unfold Nat.Deficient at hd
  unfold Nat.Abundant at ha
  omega

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.variants.odd_weird_10_pow_21 := by
  intro h1 h2 n hn hodd
  by_cases hc : n.primeFactors.card ≤ 2
  · exact h1 n hodd hc
  · exact h2 n hn hodd (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2
