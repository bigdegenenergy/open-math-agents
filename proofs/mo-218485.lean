import OMAStatements.S_mo_218485
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Group.Int.Units

open OMA.S_mo_218485
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_218485.main := by
  constructor
  · intro n E phi
    let b := Pi.basisFun ℤ (Fin n)
    let d := b.toDualEquiv
    have hp : phi = d.toLinearMap.comp E.transpose.toLin' := by
      apply LinearMap.ext
      intro x
      apply b.ext
      intro i
      change dotProduct x (E.mulVec (b i)) =
        b.toDual (E.transpose.mulVec x) (b i)
      rw [b.toDual_apply_left, Pi.basisFun_repr, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose E.transpose x, Matrix.transpose_transpose]
      change dotProduct (x ᵥ* E) (Pi.basisFun ℤ (Fin n) i) = _
      rw [Pi.basisFun_apply, dotProduct_single_one]
    rw [hp, LinearMap.coe_comp, LinearEquiv.coe_coe,
      d.bijective.of_comp_iff', ← Module.End.isUnit_iff,
      Matrix.isUnit_toLin'_iff, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_transpose, Int.isUnit_iff]
  · intro g J
    let I : Matrix (Fin g) (Fin g) ℤ := 1
    have ht : J.transpose = -J := by
      dsimp only [J]
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    have ha (x : Fin g ⊕ Fin g → ℤ) : dotProduct x (J.mulVec x) = 0 := by
      have h := Matrix.dotProduct_transpose_mulVec J x x
      rw [ht, Matrix.neg_mulVec, dotProduct_neg] at h
      omega
    have hs : J * J = -1 := by
      dsimp only [J]
      simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
        Matrix.fromBlocks_neg]
    let U := Matrix.fromBlocks I (0 : Matrix (Fin g) (Fin g) ℤ) I I
    have hu : U.det = 1 := by
      simp [U, I, Matrix.det_fromBlocks_zero₁₂]
    have hju : J * U = Matrix.fromBlocks I I (-I) 0 := by
      simp [J, U, I, Matrix.fromBlocks_multiply]
    have hd : J.det = 1 := by
      calc
        J.det = (J * U).det := by rw [Matrix.det_mul, hu, mul_one]
        _ = 1 := by rw [hju]; simp [I, Matrix.det_fromBlocks_one₁₁]
    exact ⟨ht, ha, hs, hd, ⟨(Pi.basisFun ℤ (Fin g ⊕ Fin g)).toDualEquiv⟩⟩
