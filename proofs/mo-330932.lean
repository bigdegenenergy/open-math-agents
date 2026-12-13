import OMAStatements.S_mo_330932
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_330932
open Polynomial

namespace OMA.P_mo_330932

variable {R : Type*} [CommRing R] [Nontrivial R]

lemma inverse_coefficients (m : ℕ) (q : Polynomial R) :
    X ^ (m + 1) ∣ (1 + X) * q - 1 ↔
      ∀ j : ℕ, j ≤ m → q.coeff j = (-1 : R) ^ j := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j
    induction j with
    | zero =>
        intro _
        have hzero := h 0 (Nat.zero_lt_succ m)
        simpa [add_mul, coeff_sub, coeff_add, coeff_X_mul_zero, sub_eq_zero] using hzero
    | succ j ih =>
        intro hj
        have hsucc := h (j + 1) (Nat.lt_succ_of_le hj)
        simp only [add_mul, coeff_sub, coeff_add, one_mul, coeff_X_mul,
          coeff_one, Nat.succ_ne_zero, if_false, sub_zero] at hsucc
        simpa [ih (Nat.le_of_succ_le hj), pow_succ] using eq_neg_of_add_eq_zero_left hsucc
  · intro h j hj
    cases j with
    | zero =>
        simp [add_mul, coeff_sub, coeff_add, coeff_X_mul_zero, h 0 (Nat.zero_le m)]
    | succ j =>
        have hs : j + 1 ≤ m := Nat.le_of_lt_succ hj
        simp [add_mul, coeff_sub, coeff_add, coeff_X_mul, coeff_one,
          h (j + 1) hs, h j (Nat.le_of_succ_le hs), pow_succ]

lemma series_coeff (m j : ℕ) :
    (∑ k ∈ Finset.range (m + 1), C ((-1 : R) ^ k) * X ^ k).coeff j = if j ≤ m then (-1 : R) ^ j else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

lemma degree_lower (m : ℕ) (q : Polynomial R)
    (h : ∀ j : ℕ, j ≤ m → q.coeff j = (-1 : R) ^ j) : m ≤ q.natDegree := by
  apply le_natDegree_of_ne_zero
  rw [h m le_rfl]
  clear h q
  induction m with
  | zero => simp
  | succ m ih => simpa [pow_succ] using ih

lemma series_spec (m : ℕ) :
    X ^ (m + 1) ∣ (1 + X) * (∑ k ∈ Finset.range (m + 1), C ((-1 : R) ^ k) * X ^ k) - 1 ∧
      (∑ k ∈ Finset.range (m + 1), C ((-1 : R) ^ k) * X ^ k).natDegree = m := by
  have h j (hj : j ≤ m) : (∑ k ∈ Finset.range (m + 1), C ((-1 : R) ^ k) * X ^ k).coeff j = (-1 : R) ^ j := by
    rw [series_coeff, if_pos hj]
  refine ⟨(inverse_coefficients _ _).mpr h, le_antisymm ?_ (degree_lower _ _ h)⟩
  exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [series_coeff, if_neg (not_le_of_gt hj)]

end OMA.P_mo_330932

open OMA.P_mo_330932

theorem OMA.solution : type_of% @OMA.S_mo_330932.main := by
  have hneg : (-1 : ZMod 2) = 1 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m q h
    have hc := (inverse_coefficients m q).mp h
    exact ⟨hc, degree_lower m q hc⟩
  · intro m
    exact series_spec (R := ℤ) m
  · intro n q h
    have hc := (inverse_coefficients n q).mp h
    exact ⟨by simpa [hneg] using hc, degree_lower n q hc⟩
  · intro n
    simpa [hneg] using series_spec (R := ZMod 2) n
