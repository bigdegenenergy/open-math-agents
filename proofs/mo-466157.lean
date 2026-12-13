import OMAStatements.S_mo_466157
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.RingTheory.Ideal.Quotient.Defs

open OMA.S_mo_466157

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  constructor
  · intro R _ n A
    exact Matrix.isUnit_iff_isUnit_det A
  · intro R _ I n
    let f := Matrix.GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)
    refine ⟨f.ker, MonoidHom.normal_ker f, ?_⟩
    intro X
    rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.ext_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    have hOne : Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) i j) =
        (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    change Ideal.Quotient.mk I ((X : Matrix (Fin n) (Fin n) R) i j) =
      (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j ↔ _
    rw [← hOne, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
