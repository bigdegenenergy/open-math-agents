import OMAStatements.S_mo_410531
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open OMA.S_mo_410531

namespace OMA.P_mo_410531

lemma twisted_eq (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistedDivisor χ n = χ n * ((Nat.divisors n).card : ℂ) := by
  classical
  unfold twistedDivisor
  calc
    _ = ∑ _d ∈ Nat.divisors n, χ n := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end OMA.P_mo_410531

open OMA.P_mo_410531

theorem OMA.solution : type_of% @OMA.S_mo_410531.main := by
  classical
  refine ⟨twisted_eq, ?_⟩
  intro q hq a ha N h
  let s := Finset.Icc 1 N
  let w (n : ℕ) : ℂ := (((Nat.divisors n).card * (Nat.divisors (n + h)).card : ℕ) : ℂ)
  change ∑ n ∈ s.filter (fun n : ℕ => (n : ZMod q) = a), w n =
    (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * ∑ n ∈ s, twistedDivisor χ n * ((Nat.divisors (n + h)).card : ℂ)
  have hswap :
      (∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * ∑ n ∈ s, twistedDivisor χ n * ((Nat.divisors (n + h)).card : ℂ)) =
      ∑ n ∈ s, ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ * χ n) * w n := by
    simp only [twisted_eq, Finset.mul_sum, w, Nat.cast_mul, mul_assoc]
    exact Finset.sum_comm
  have htot : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [hswap, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  by_cases hn : (n : ZMod q) = a
  · simp only [hn, if_true, ← mul_assoc, inv_mul_cancel₀ htot, one_mul]
  · simp only [hn, Ne.symm hn, if_false, zero_mul, mul_zero]
