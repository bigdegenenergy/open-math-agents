import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R4.H1.R3.H1.R2.H2.R1.H1: in ZMod p put x = 2, so x^d = -1 and d is the
-- least such exponent. If x^m = 1 or x^m = -1 then d | m: write m = d * k + r with r < d, then x^r is
-- 1 or -1; x^r = -1 with r < d is excluded, and x^r = 1 with 0 < r gives x^(d - r) = -1. Apply this to
-- m = a (x^a = -1) and m = p - 1 (Fermat).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  show ∀ p a d : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 2 ^ a →
    p ∣ 1 + 2 ^ d → (∀ j < d, ¬ p ∣ 1 + 2 ^ j) →
    d ∣ Nat.gcd a (p - 1)
  intro p a d hp hp2 ha hd hmin
  haveI := Fact.mk hp
  have hiff : ∀ j : ℕ, p ∣ 1 + 2 ^ j ↔ (2 : ZMod p) ^ j = -1 := by
    intro j
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hd
      have h2 : p ∣ 2 := by simpa using hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
    · exact h0
  have hxd : (2 : ZMod p) ^ d = -1 := (hiff d).mp hd
  have key : ∀ m : ℕ, ((2 : ZMod p) ^ m = 1 ∨ (2 : ZMod p) ^ m = -1) → d ∣ m := by
    intro m hm
    have hm' : (2 : ZMod p) ^ m = (-1) ^ (m / d) * (2 : ZMod p) ^ (m % d) := by
      conv_lhs => rw [← Nat.div_add_mod m d]
      rw [pow_add, pow_mul, hxd]
    have hrd : m % d < d := Nat.mod_lt _ hd0
    have hr1 : (2 : ZMod p) ^ (m % d) = 1 ∨ (2 : ZMod p) ^ (m % d) = -1 := by
      rcases neg_one_pow_eq_or (ZMod p) (m / d) with hs | hs <;> rcases hm with h' | h'
      · left; linear_combination h' - hm' - (2 : ZMod p) ^ (m % d) * hs
      · right; linear_combination h' - hm' - (2 : ZMod p) ^ (m % d) * hs
      · right; linear_combination hm' - h' + (2 : ZMod p) ^ (m % d) * hs
      · left; linear_combination hm' - h' + (2 : ZMod p) ^ (m % d) * hs
    rcases Nat.eq_zero_or_pos (m % d) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      rcases hr1 with h1 | h1
      · have e : (2 : ZMod p) ^ d = (2 : ZMod p) ^ (d - m % d) * (2 : ZMod p) ^ (m % d) := by
          rw [← pow_add, Nat.sub_add_cancel hrd.le]
        rw [h1, mul_one, hxd] at e
        exact hmin (d - m % d) (Nat.sub_lt hd0 hpos) ((hiff _).mpr e.symm)
      · exact hmin (m % d) hrd ((hiff _).mpr h1)
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  exact Nat.dvd_gcd (key a (Or.inr ((hiff a).mp ha)))
    (key (p - 1) (Or.inl (ZMod.pow_card_sub_one_eq_one h20)))
