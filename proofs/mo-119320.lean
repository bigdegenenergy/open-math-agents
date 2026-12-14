import OMAStatements.S_mo_119320
import Mathlib.Tactic

open OMA.S_mo_119320

namespace OMA.P_mo_119320

abbrev Q := QuaternionAlgebra ℝ (1 : ℝ) 0 (1 : ℝ)
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def encode (q : Q) : M :=
  !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]

end OMA.P_mo_119320

open OMA.P_mo_119320

theorem OMA.solution : type_of% @OMA.S_mo_119320.main := by
  let decode (m : M) : Q :=
    ⟨(m 0 0 + m 1 1) / 2, (m 0 0 - m 1 1) / 2,
      (m 0 1 + m 1 0) / 2, (m 0 1 - m 1 0) / 2⟩
  refine ⟨{
    toFun := encode
    invFun := decode
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
    map_add' := ?_
    commutes' := ?_ }⟩
  · intro a
    apply QuaternionAlgebra.ext <;>
      simp [decode, encode, Matrix.of_apply] <;> ring
  · intro m
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [encode, decode, Matrix.of_apply] <;> ring
  · intro a b
    cases a
    cases b
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [encode, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;> ring
  · intro a b
    cases a
    cases b
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [encode, Matrix.add_apply, Matrix.of_apply] <;> ring
  · intro r
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [encode, QuaternionAlgebra.algebraMap_eq, Matrix.algebraMap_matrix_apply,
        Matrix.of_apply]
