import OMAStatements.S_mo_473003
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_473003

theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two, matA, ← Real.exp_add]
    · simpa [Matrix.det_fin_two, matB, pow_two] using Real.cosh_sq_sub_sinh_sq t
    · simpa [Matrix.det_fin_two, matK, pow_two, sub_neg_eq_add] using
        Real.cos_sq_add_sin_sq t
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matA, Matrix.mul_fin_two, neg_add_rev, Real.exp_add, mul_comm]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matB, Matrix.mul_fin_two, Real.cosh_add, Real.sinh_add] <;> ring
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matK, Matrix.mul_fin_two, Real.cos_add, Real.sin_add] <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [genA, genB, genK, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_fin_two] <;> ring
