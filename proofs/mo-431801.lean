import OMAStatements.S_mo_431801
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_431801

theorem OMA.solution : type_of% @OMA.S_mo_431801.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    simp only [Quaternion.re_sub, Quaternion.re_mul]
    ring
  · intro v
    refine ⟨rfl, ?_⟩
    funext i
    fin_cases i <;> rfl
  · intro q h
    exact Quaternion.ext _ _ h.symm rfl rfl rfl
  · intro c u v
    constructor
    · apply Quaternion.ext <;>
        simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add] <;>
        simp [imQuat]
    · apply Quaternion.ext <;>
        simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
        simp [imQuat]
  · intro u v
    apply Quaternion.ext <;>
      simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      simp [imQuat, cross_apply, two_nsmul, Pi.add_apply] <;> ring
