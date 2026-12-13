import OMAStatements.S_mo_395914
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Polynomial Polynomial.Chebyshev

namespace OMA.P_mo_395914

theorem pell (n : ℤ) :
    (T ℂ n) ^ 2 - 1 = (X ^ 2 - 1) * (U ℂ (n - 1)) ^ 2 := by
  apply eq_of_infinite_eval_eq
  have heval (z : ℂ) :
      ((T ℂ n) ^ 2 - 1).eval z = ((X ^ 2 - 1) * (U ℂ (n - 1)) ^ 2).eval z := by
    obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
    simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X, T_complex_cos]
    have h := U_complex_cos θ (n - 1)
    have hn : ((n - 1 : ℤ) : ℂ) + 1 = (n : ℂ) := by
      push_cast
      ring
    rw [hn] at h
    calc
      Complex.cos (n * θ) ^ 2 - 1 = -Complex.sin (n * θ) ^ 2 := by
        linear_combination Complex.sin_sq_add_cos_sq (n * θ)
      _ = (Complex.cos θ ^ 2 - 1) * (U ℂ (n - 1)).eval (Complex.cos θ) ^ 2 := by
        rw [← h]
        linear_combination -((U ℂ (n - 1)).eval (Complex.cos θ)) ^ 2 *
          Complex.sin_sq_add_cos_sq θ
  simpa only [heval, Set.setOf_true] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)

theorem critical (m : ℕ) (z : ℂ) :
    (U ℂ m).eval z = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < m + 1 ∧
        z = (Real.cos ((k : ℝ) * Real.pi / ((m : ℝ) + 1)) : ℂ) := by
  classical
  have hcard : (U ℝ m).roots.card = (U ℝ m).natDegree := by
    rw [roots_U_real, natDegree_U_natCast, Finset.card_val, Finset.card_image_of_injOn,
      Finset.card_range]
    exact (Finset.range m).nodup_map_iff_injOn.mp (roots_U_real_nodup m)
  have hmap := roots_map_of_injective_of_card_eq_natDegree
    (f := Complex.ofRealHom) Complex.ofReal_injective hcard
  rw [map_U, roots_U_real] at hmap
  have hnz : U ℂ m ≠ 0 := U_ne_zero ℂ m (by omega)
  change (U ℂ m).IsRoot z ↔ _
  rw [← mem_roots hnz, ← hmap, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j + 1, by omega, by omega, by simp only [Nat.cast_add, Nat.cast_one]; rfl⟩
  · rintro ⟨k, hk, hkm, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    refine ⟨_, ⟨j, by omega, ?_⟩, rfl⟩
    push_cast
    rfl

end OMA.P_mo_395914

open OMA.P_mo_395914

theorem OMA.solution : type_of% @OMA.S_mo_395914.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hvalue (k : ℕ) :
      (T ℂ n).eval (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) = (-1 : ℂ) ^ k := by
    rw [← complex_ofReal_eval_T, eval_T_real_cos_int_mul_pi_div hn0,
      Int.cast_negOnePow_natCast]
    push_cast
    rfl
  have hcrit (z : ℂ) : (T ℂ n).derivative.eval z = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ z = (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) := by
    have hnC : (((n : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast hn0
    rw [T_derivative_eq_U, eval_mul, eval_intCast, mul_eq_zero, or_iff_right hnC]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simpa only [Nat.cast_succ, Int.natCast_succ, add_sub_cancel_right] using critical m z
  refine ⟨pell n, ?_, hcrit, fun k _ _ => hvalue k⟩
  intro z hz
  obtain ⟨k, _, _, rfl⟩ := (hcrit z).mp hz
  rw [hvalue]
  exact neg_one_pow_eq_or ℂ k
