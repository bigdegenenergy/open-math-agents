import OMAStatements.S_mo_331556
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_331556
open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B hAB
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [zero_smul, exp_zero]
    rfl
  · intro t x
    simpa only [map_zero, add_zero, ContinuousLinearMap.mul_apply] using
      (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  · intro s t x
    have h : Commute (t • A) (s • B) :=
      ((show Commute A B from hAB).smul_left t).smul_right s
    letI : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
    have hexp : exp (t • A) * exp (s • B) = exp (s • B) * exp (t • A) := by
      rw [← exp_add_of_commute h, ← exp_add_of_commute h.symm, add_comm]
    exact congrArg (fun f : E →L[ℝ] E => f x) hexp
