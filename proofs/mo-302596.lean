import OMAStatements.S_mo_302596
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order

open OMA.S_mo_302596
open scoped Finset

namespace OMA.P_mo_302596

lemma factor_product (n : ℕ) (hn : n ≠ 0) (s : Finset ℕ)
    (hs : n.primeFactors ⊆ s) :
    (∏ p ∈ s, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      symm
      refine Finset.prod_subset hs ?_
      intro p _ hp
      have hz : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
      rw [hz, pow_zero]
    _ = (n : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ))
        (Nat.prod_primeFactors_pow_factorization hn).symm
      simpa only [Nat.cast_prod, Nat.cast_pow] using h

end OMA.P_mo_302596

theorem OMA.solution : type_of% @OMA.S_mo_302596.main := by
  intro x hx
  let s := x.num.natAbs.primeFactors ∪ x.den.primeFactors
  change |(x : ℝ)| * (∏ p ∈ s, (p : ℝ) ^ (-padicValRat p x)) = 1
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hprod : (∏ p ∈ s, (p : ℝ) ^ (-padicValRat p x)) =
      (x.den : ℝ) / (x.num.natAbs : ℝ) := by
    calc
      _ = ∏ p ∈ s, (p : ℝ) ^ x.den.factorization p /
          (p : ℝ) ^ x.num.natAbs.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hprime : p.Prime := (Finset.mem_union.mp hp).elim
          Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
        rw [padicValRat_def, padicValInt, neg_sub,
          ← Nat.factorization_def _ hprime, ← Nat.factorization_def _ hprime,
          zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
      _ = _ := by
        rw [Finset.prod_div_distrib,
          OMA.P_mo_302596.factor_product _ x.den_ne_zero _ Finset.subset_union_right,
          OMA.P_mo_302596.factor_product _ hn _ Finset.subset_union_left]
  rw [hprod, Rat.cast_def, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg x.den)]
  have hn0 : (x.num.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hd0 : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  rw [div_mul_div_cancel₀ hd0, div_self hn0]
