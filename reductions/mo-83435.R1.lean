import OMAStatements.S_mo_83435
import Mathlib

/- Reduction and proof of the exponent-one case. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_83435_R1

open scoped BigOperators

/-- The classical unique-factorization case, for the whole prime family. -/
def H1 : Prop :=
  LinearIndependent ℚ (fun k : ℕ => Real.log (Nat.nth Nat.Prime k : ℝ))

/-- The remaining cases, with exponent at least two. -/
def H2 : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)

private theorem log_prime_prod (s : Finset ℕ) (a : ℕ → ℕ) :
    Real.log (↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ a i) : ℝ) =
      ∑ i ∈ s, (a i : ℝ) * Real.log (Nat.nth Nat.Prime i : ℝ) := by
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_nth_prime i).ne_zero))]
  simp only [Real.log_pow]

private theorem prime_prod_factorization (s : Finset ℕ) (a : ℕ → ℕ)
    (j : ℕ) (hj : j ∈ s) :
    (∏ i ∈ s, Nat.nth Nat.Prime i ^ a i).factorization (Nat.nth Nat.Prime j) = a j := by
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (Nat.prime_nth_prime i).ne_zero)]
  simp only [(Nat.prime_nth_prime _).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp
  · intro i _ hij
    exact if_neg (fun h => hij (Nat.nth_injective Nat.infinite_setOfPred_prime h))

/-- Clear denominators, split signed exponents, and compare prime factorizations. -/
theorem h1_proved : H1 := by
  classical
  unfold H1
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s c hc j hj
  let a : ℕ → ℕ := fun i => (c i).toNat
  let b : ℕ → ℕ := fun i => (-c i).toNat
  have hsplit (i : ℕ) : (c i : ℝ) = (a i : ℝ) - (b i : ℝ) := by
    exact_mod_cast ((c i).toNat_sub_toNat_neg).symm
  have hsum : (∑ i ∈ s, ((a i : ℝ) - (b i : ℝ)) * Real.log (Nat.nth Nat.Prime i : ℝ)) = 0 := by
    simpa only [zsmul_eq_mul, hsplit] using hc
  have hlog : Real.log (↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ a i) : ℝ) =
      Real.log (↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ b i) : ℝ) := by
    rw [log_prime_prod, log_prime_prod]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [sub_mul] using hsum
  have hpos (d : ℕ → ℕ) : (0 : ℝ) < ↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ d i) := by
    simp only [Nat.cast_prod, Nat.cast_pow]
    exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (Nat.prime_nth_prime i).pos) _)
  have hprod : (∏ i ∈ s, Nat.nth Nat.Prime i ^ a i) = ∏ i ∈ s, Nat.nth Nat.Prime i ^ b i := by
    exact_mod_cast (Real.log_injOn_pos (hpos a) (hpos b) hlog)
  have hexp : a j = b j := by
    rw [← prime_prod_factorization s a j hj, ← prime_prod_factorization s b j hj, hprod]
  rw [← (c j).toNat_sub_toNat_neg]
  change (a j : ℤ) - (b j : ℤ) = 0
  rw [hexp, sub_self]

/-- Split the positive exponents into one and the higher powers. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_83435.main := by
  intro h1 h2 q hq
  by_cases he : q = 1
  · subst q
    simpa only [pow_one, H1] using h1
  · exact h2 q (by omega)

end OMA.R_mo_83435_R1
