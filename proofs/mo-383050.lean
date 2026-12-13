import OMAStatements.S_mo_383050
import Mathlib.LinearAlgebra.Matrix.Permutation

open OMA.S_mo_383050
open Equiv

theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · ext v p
    rfl
  · intro σ τ
    ext v p
    rfl
  · intro σ
    let π : Perm (Fin k × Fin 2) := Equiv.prodCongrLeft (fun _ : Fin 2 => σ⁻¹)
    have hmatrix : blockPerm σ = Matrix.toLin' (π.permMatrix ℝ) := by
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
      rfl
    have hsign : Perm.sign π = 1 := by
      dsimp only [π]
      rw [Perm.sign_prodCongrLeft, Fin.prod_univ_two]
      rcases Int.units_eq_one_or (Perm.sign σ⁻¹) with h | h <;> simp [h]
    rw [hmatrix, LinearMap.det_toLin', Matrix.det_permutation, hsign]
    simp
