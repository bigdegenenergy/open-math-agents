import OMAReductions.R_mo_512916_R1
import Mathlib.Analysis.Matrix.Order

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_512916 (composeChoi)
open scoped ComplexOrder Kronecker MatrixOrder

theorem OMA.solution : OMA.R_mo_512916_R1.H1 := by
  classical
  intro n P Q hP hQ htr
  let A (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Q.submatrix (fun b => (i, b)) (fun b => (i, b))
  have hA (i : Fin n) : (A i).PosSemidef := hQ.submatrix _
  let D (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun j => if j = i then 1 else 0)
  have hD (i : Fin n) : (D i).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    by_cases h : j = i <;> simp [h]
  let E := ∑ a : Fin n, D a ⊗ₖ (A a ⊗ₖ A a)
  have hE : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun a _ => ((hD a).kronecker ((hA a).kronecker (hA a))).nonneg)
  have hEntry (i b r j c s : Fin n) :
      E (i, b, r) (j, c, s) = if i = j then A i b c * A i r s else 0 := by
    by_cases h : i = j
    · subst j
      simp [E, D, Matrix.sum_apply]
    · simp [E, D, Matrix.sum_apply, h]
  refine ⟨E, hE, ?_, ?_⟩
  · intro i b r j c s
    rw [hEntry, hEntry]
    simp [mul_comm]
  · intro i b j c
    by_cases h : i = j
    · subst j
      simp only [hEntry, if_true, ← Finset.mul_sum]
      change A i b c * (∑ r : Fin n, Q (i, r) (i, r)) = _
      rw [htr i, mul_one]
      simp [A, composeChoi, hP, ite_and]
    · simp [hEntry, h, composeChoi, hP]
