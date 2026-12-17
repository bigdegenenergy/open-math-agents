import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1
import Mathlib

/-!
# Rational basis extraction for the trilinear trace identity

Evaluate the trace identity at the three matrix units `E a b`, `E c d`, `E e f`.
The left side is `tr (E a b * E c d * E e f) = [b = c] [d = e] [f = a]`.
Each linear form on the right side reduces to one coefficient.
-/

namespace OMA.P_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H2

/-- The matrix unit with entry `1` at position `(a, b)`. -/
def E (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = a ∧ j = b then 1 else 0

lemma E_apply (a b i j : Fin 3) : E a b i j = if i = a ∧ j = b then 1 else 0 := rfl

lemma pair_unit (x : Fin 3 → Fin 3 → ℚ) (a b : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 3, x i j * E a b i j = x a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [E_apply]
  · intro j _ hj
    simp [E_apply, hj]
  · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [E_apply, hi]
  · simp

lemma trace_E (a b c d e f : Fin 3) :
    (E a b * E c d * E e f).trace = if b = c ∧ d = e ∧ f = a then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single b]
      · by_cases h3 : a = f
        · subst h3
          by_cases h1 : b = c <;> by_cases h2 : d = e <;> simp [h1, h2]
        · have h3' : ¬ f = a := fun h => h3 h.symm
          simp [h3, h3']
      · intro k _ hk
        simp [hk]
      · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [hi]
  · simp

end OMA.P_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H2

open OMA.P_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1.H2 := by
  intro u v w h a b c d e f
  have key := h (E a b) (E c d) (E e f)
  rw [trace_E] at key
  have e2 : ∑ r : Fin 22,
      (∑ i : Fin 3, ∑ j : Fin 3, u r i j * E a b i j) *
      (∑ i : Fin 3, ∑ j : Fin 3, v r i j * E c d i j) *
      (∑ i : Fin 3, ∑ j : Fin 3, w r i j * E e f i j) =
      ∑ r : Fin 22, u r a b * v r c d * w r e f :=
    Finset.sum_congr rfl fun r _ => by
      rw [pair_unit (u r) a b, pair_unit (v r) c d, pair_unit (w r) e f]
  rw [← e2, ← key]
