import OMAStatements.S_mo_81417
import Mathlib.Tactic

open OMA.S_mo_81417

theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inv_mul_cancel₀ hq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mul_inv_cancel₀ hq]
  · intro a b c d hg
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        push_cast [Matrix.mul_apply, Fin.sum_univ_two] <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        push_cast <;> field_simp [hq] <;> ring
    · rw [Matrix.det_fin_two_of] at hg ⊢
      calc
        _ = (1 + N * a) * (1 + N * d) - (N * b) * (N * c) := by ring
        _ = 1 := hg
    · change N ^ 2 ∣ N ^ 2 * c
      exact ⟨c, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      field_simp [hq] <;> ring
