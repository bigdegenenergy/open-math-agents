import OMAStatements.S_mo_458650
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_458650

namespace OMA.P_mo_458650

variable {R : Type} [CommRing R] {k : ℕ}

lemma pad_cast (A : Matrix (Fin k) (Fin k) R) (i j : Fin k) :
    padMatrix A i.castSucc j.castSucc = A i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  simp [padMatrix, hi, hj]

lemma pad_last_row (A : Matrix (Fin k) (Fin k) R) (j : Fin (k + 1)) :
    padMatrix A (Fin.last k) j = 0 := by
  simp [padMatrix]

lemma pad_last_col (A : Matrix (Fin k) (Fin k) R) (i : Fin (k + 1)) :
    padMatrix A i (Fin.last k) = 0 := by
  simp [padMatrix]

lemma pad_mul (A B : Matrix (Fin k) (Fin k) R) :
    padMatrix (A * B) = padMatrix A * padMatrix B := by
  apply Matrix.ext
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [pad_cast, pad_last_row, pad_last_col, Matrix.mul_apply, Fin.sum_univ_castSucc]

lemma pad_sub (A B : Matrix (Fin k) (Fin k) R) :
    padMatrix (A - B) = padMatrix A - padMatrix B := by
  apply Matrix.ext
  intro i j
  change padMatrix (A - B) i j = padMatrix A i j - padMatrix B i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [pad_cast, pad_last_row, pad_last_col] <;> rfl

def padLinear (R : Type) [CommRing R] (k : ℕ) :
    Matrix (Fin k) (Fin k) R →ₗ[R] Matrix (Fin (k + 1)) (Fin (k + 1)) R where
  toFun := padMatrix
  map_add' A B := by
    apply Matrix.ext
    intro i j
    change padMatrix (A + B) i j = padMatrix A i j + padMatrix B i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [pad_cast, pad_last_row, pad_last_col] <;> rfl
  map_smul' c A := by
    apply Matrix.ext
    intro i j
    change padMatrix (c • A) i j = c • padMatrix A i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [pad_cast, pad_last_row, pad_last_col] <;> rfl

end OMA.P_mo_458650

open OMA.P_mo_458650

theorem OMA.solution : type_of% @OMA.S_mo_458650.main := by
  intro R _ k
  refine ⟨padLinear R k, fun _ => rfl, ?_, ?_⟩
  · intro A B
    change padMatrix (A * B - B * A) = padMatrix A * padMatrix B - padMatrix B * padMatrix A
    rw [pad_sub, pad_mul, pad_mul]
  · intro A B h
    apply Matrix.ext
    intro i j
    have h' := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) R =>
      M i.castSucc j.castSucc) h
    change padMatrix A i.castSucc j.castSucc = padMatrix B i.castSucc j.castSucc at h'
    simpa only [pad_cast] using h'
