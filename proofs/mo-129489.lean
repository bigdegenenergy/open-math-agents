import OMAStatements.S_mo_129489
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Ring

open OMA.S_mo_129489
open scoped BigOperators

namespace OMA.P_mo_129489

lemma sandwich {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * Matrix.single i j (1 : R) * B) i j = A i i * B j j := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k : Fin n, if k = j then A i i * B j j else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = j
      · subst k
        simp
      · simp [h, Matrix.mul_single_apply_of_ne]
    _ = _ := by simp

lemma diagonalEntry {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (ad X (ad Y (Matrix.single i j 1))) i j =
      (X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j := by
  let E : Matrix (Fin n) (Fin n) R := Matrix.single i j 1
  change (X * (Y * E - E * Y) - (Y * E - E * Y) * X) i j = _
  rw [mul_sub, sub_mul, ← mul_assoc X Y E, ← mul_assoc X E Y, mul_assoc E Y X]
  simp only [Matrix.sub_apply]
  dsimp only [E]
  simp only [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, mul_one, one_mul,
    sandwich]
  ring

lemma basisRepr {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.stdBasis R (Fin n) (Fin n)).repr A (i, j) = A i j := by
  simp [Matrix.stdBasis]

end OMA.P_mo_129489

open OMA.P_mo_129489

theorem OMA.solution : type_of% @OMA.S_mo_129489.main := by
  intro R _ n X Y hX hY
  rw [LinearMap.trace_eq_matrix_trace R (Matrix.stdBasis R (Fin n) (Fin n))]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, LinearMap.comp_apply,
    basisRepr, diagonalEntry]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n : R) * (X * Y).trace -
    (∑ i : Fin n, X i i * Y.trace) - (∑ i : Fin n, Y i i * X.trace) +
    (n : R) * (Y * X).trace = 2 * (n : R) * (X * Y).trace
  simp only [hX, hY, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [Matrix.trace_mul_comm Y X]
  ring
