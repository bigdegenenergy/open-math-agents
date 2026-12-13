import OMAStatements.S_mo_319770
import Mathlib.LinearAlgebra.Matrix.Adjugate

open OMA.S_mo_319770

namespace OMA.P_mo_319770

def conjugate {n : ℕ} (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have h := Matrix.mem_specialUnitaryGroup_iff.mp A.property
  refine ⟨A.val.map (starRingEnd ℂ), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · exact Matrix.map_star_mem_unitaryGroup_iff.mpr h.1
  · change ((starRingEnd ℂ).mapMatrix A.val).det = 1
    simpa only [h.2, map_one] using ((starRingEnd ℂ).map_det A.val).symm

theorem conjugate_twice {n : ℕ} (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    conjugate (conjugate A) = A := by
  apply Subtype.ext
  ext i j
  change star (star (A.val i j)) = A.val i j
  exact star_star _

def jMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def jUnitary : Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨jMatrix, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · simp [jMatrix, Matrix.det_fin_two_of]

theorem star_eq_adjugate (A : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star A.val = Matrix.adjugate A.val := by
  have h := Matrix.mem_specialUnitaryGroup_iff.mp A.property
  have hLeft : star A.val * A.val = 1 := Matrix.mem_unitaryGroup_iff'.mp h.1
  have hRight : A.val * Matrix.adjugate A.val = 1 := by
    rw [Matrix.mul_adjugate, h.2, one_smul]
  calc
    star A.val = star A.val * (A.val * Matrix.adjugate A.val) := by rw [hRight, mul_one]
    _ = Matrix.adjugate A.val := by rw [← mul_assoc, hLeft, one_mul]

theorem j_mul (M : Matrix (Fin 2) (Fin 2) ℂ) :
    jMatrix * M * star jMatrix = (Matrix.adjugate M).transpose := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.vecMul_apply_eq_sum]

end OMA.P_mo_319770

open OMA.P_mo_319770

theorem OMA.solution : type_of% @OMA.S_mo_319770.main := by
  constructor
  · intro n
    let φ : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
      { toFun := conjugate
        invFun := conjugate
        left_inv := conjugate_twice
        right_inv := conjugate_twice
        map_mul' := by
          intro A B
          apply Subtype.ext
          exact Matrix.map_mul (f := starRingEnd ℂ) }
    exact ⟨φ, fun _ => rfl, conjugate_twice⟩
  · refine ⟨jUnitary, ?_⟩
    intro A
    change jMatrix * A.val * star jMatrix = A.val.map (starRingEnd ℂ)
    rw [j_mul, ← star_eq_adjugate]
    rfl
