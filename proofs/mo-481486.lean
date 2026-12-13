import OMAStatements.S_mo_481486
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open OMA.S_mo_481486

namespace OMA.P_mo_481486

theorem gram_mul {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) :
    (X * B).transpose * (X * B) = B.transpose * (X.transpose * X) * B := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end OMA.P_mo_481486

open OMA.P_mo_481486

theorem OMA.solution : type_of% @OMA.S_mo_481486.main := by
  intro n p C
  have energy (X : Matrix (Fin n) (Fin p) ℝ) (hX : X ∈ stiefelC n p C) :
      ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2 = C.trace := by
    change X.transpose * X = C at hX
    rw [← hX, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  refine ⟨energy, ?_, ?_⟩
  · have closed : IsClosed (stiefelC n p C) := by
      exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    let lower : Fin n → Fin p → ℝ := fun _ _ => -(C.trace + 1)
    let upper : Fin n → Fin p → ℝ := fun _ _ => C.trace + 1
    have box : IsCompact (Set.Icc lower upper) := isCompact_Icc
    refine box.of_isClosed_subset closed ?_
    intro X hX
    have bound (i : Fin n) (j : Fin p) : (X i j) ^ 2 ≤ C.trace := by
      rw [← energy X hX]
      calc
        (X i j) ^ 2 ≤ ∑ k : Fin p, (X i k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (X i k)) (Finset.mem_univ j)
        _ ≤ ∑ l : Fin n, ∑ k : Fin p, (X l k) ^ 2 :=
          Finset.single_le_sum
            (fun l _ => Finset.sum_nonneg (fun k _ => sq_nonneg (X l k))) (Finset.mem_univ i)
    constructor
    · intro i j
      change -(C.trace + 1) ≤ X i j
      nlinarith [bound i j, sq_nonneg (X i j + 1)]
    · intro i j
      change X i j ≤ C.trace + 1
      nlinarith [bound i j, sq_nonneg (X i j - 1)]
  · intro B Binv hB hBinv hC
    have forward (X : stiefelC n p 1) : X.val * B ∈ stiefelC n p C := by
      have hX : X.val.transpose * X.val = 1 := X.property
      change (X.val * B).transpose * (X.val * B) = C
      rw [gram_mul, hX, Matrix.mul_one, hC]
    have backward (X : stiefelC n p C) : X.val * Binv ∈ stiefelC n p 1 := by
      have hX : X.val.transpose * X.val = C := X.property
      change (X.val * Binv).transpose * (X.val * Binv) = 1
      rw [gram_mul, hX, hC, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hB,
        Matrix.transpose_one, Matrix.one_mul, hB]
    exact ⟨{
      toFun := fun X => ⟨X.val * B, forward X⟩
      invFun := fun X => ⟨X.val * Binv, backward X⟩
      left_inv := fun X => Subtype.ext (by
        change (X.val * B) * Binv = X.val
        rw [Matrix.mul_assoc, hB, Matrix.mul_one])
      right_inv := fun X => Subtype.ext (by
        change (X.val * Binv) * B = X.val
        rw [Matrix.mul_assoc, hBinv, Matrix.mul_one])
      continuous_toFun := (continuous_subtype_val.matrix_mul continuous_const).subtype_mk _
      continuous_invFun := (continuous_subtype_val.matrix_mul continuous_const).subtype_mk _
    }⟩
