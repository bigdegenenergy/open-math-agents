import OMAStatements.S_mo_139299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt (1/2), ?_, fun x y hxy => ?_⟩
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  · have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
    nlinarith [sq_nonneg (x-y), ht]
