import OMAStatements.S_mo_280568
import Mathlib.Algebra.Module.Submodule.Basic

open OMA.S_mo_280568

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  let r := Fin.last n
  let Good (A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) : Prop :=
    ∀ j, (A.val - 1) r j ∈ I
  have row_mul (A : Matrix.GeneralLinearGroup (Fin (n + 1)) R)
      (hA : Good A) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
      ((A.val - 1) * B) r j ∈ I := by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem I fun k _ => Ideal.mul_mem_right (B k j) I (hA k)
  refine ⟨{
    carrier := {A | Good A}
    mul_mem' := ?mul
    one_mem' := ?one
    inv_mem' := ?inv
  }, fun A => Iff.rfl⟩
  case one =>
    change Good 1
    intro j
    change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1) r j ∈ I
    rw [sub_self]
    exact I.zero_mem
  case mul =>
    intro A B hA hB
    change Good (A * B)
    intro j
    have h := I.add_mem (row_mul A hA B.val j) (hB j)
    change (((A.val - 1) * B.val + (B.val - 1)) r j) ∈ I at h
    rw [Matrix.sub_mul, one_mul, sub_add_sub_cancel] at h
    exact h
  case inv =>
    intro A hA
    change Good A⁻¹
    intro j
    have h := row_mul A hA (A⁻¹).val j
    have hmul : A.val * (A⁻¹).val = 1 := A.mul_inv
    rw [Matrix.sub_mul, hmul, one_mul] at h
    have hneg := I.neg_mem h
    change (-(1 - (A⁻¹).val)) r j ∈ I at hneg
    rwa [neg_sub] at hneg
