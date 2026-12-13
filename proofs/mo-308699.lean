import OMAStatements.S_mo_308699
import Mathlib.LinearAlgebra.Matrix.Block

open OMA.S_mo_308699

theorem OMA.solution : type_of% @OMA.S_mo_308699.main := by
  intro k _ n g hg
  have hblock : (g : Matrix (Fin n) (Fin n) k).BlockTriangular id :=
    fun {i j} h => hg i j h
  have hinv : isUpperTri (↑(g⁻¹) : Matrix (Fin n) (Fin n) k) := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    have h := Matrix.blockTriangular_inv_of_blockTriangular hblock
    exact fun i j hij => h hij
  refine ⟨hinv, ?_⟩
  intro X hX
  have hleft : isHessenberg ((↑(g⁻¹) : Matrix (Fin n) (Fin n) k) * X) := by
    intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a < i
    · rw [hinv i a ha, zero_mul]
    · have hai : i.val ≤ a.val := le_of_not_gt ha
      rw [hX a j (lt_of_lt_of_le hij hai), mul_zero]
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : j < a
  · rw [hg a j ha, mul_zero]
  · have haj : a.val ≤ j.val := le_of_not_gt ha
    exact mul_eq_zero_of_left (hleft i a (by omega)) _
