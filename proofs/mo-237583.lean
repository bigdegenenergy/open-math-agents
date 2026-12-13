import OMAStatements.S_mo_237583
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_237583
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  constructor
  · intro k _ A _ _ _ X Y _ _ _ _ _ _ ha hx hy
    refine ⟨fun e => ?_⟩
    have h := e.finrank_eq
    simp only [Module.finrank_tensorProduct] at h
    let a := Module.finrank k A
    let x := Module.finrank k X
    let y := Module.finrank k Y
    change (a * x) * (a * y) = a * (x * y) at h
    have ha' : 1 < a := ha
    have hp : 0 < a * (x * y) :=
      Nat.mul_pos (Nat.zero_lt_of_lt ha') (Nat.mul_pos hx hy)
    have hlt : a * (x * y) < (a * x) * (a * y) := calc
      a * (x * y) = 1 * (a * (x * y)) := (one_mul _).symm
      _ < a * (a * (x * y)) := Nat.mul_lt_mul_of_pos_right ha' hp
      _ = (a * x) * (a * y) := by ac_rfl
    exact hlt.ne h.symm
  · intro k _ A _ _ X Y _ _ _ _
    exact ⟨TensorProduct.AlgebraTensorModule.distribBaseChange k A X Y,
      fun a x y => TensorProduct.AlgebraTensorModule.distribBaseChange_tmul k A x y a⟩
