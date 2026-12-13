import OMAStatements.S_mo_47312
import Mathlib.Analysis.Matrix.PosDef

open OMA.S_mo_47312
open Matrix
open scoped ComplexOrder Kronecker

namespace OMA.P_mo_47312

theorem conjugate_sum {n m : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (V : unitary (Matrix (Fin m) (Fin m) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin m) (Fin m) ℂ) :
    ((↑U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (↑V : Matrix (Fin m) (Fin m) ℂ)) *
      (A ⊗ₖ 1 + 1 ⊗ₖ C) *
      ((↑(star U) : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (↑(star V) : Matrix (Fin m) (Fin m) ℂ)) =
      (Unitary.conjStarAlgAut ℂ _ U A) ⊗ₖ 1 + 1 ⊗ₖ (Unitary.conjStarAlgAut ℂ _ V C) := by
  simp only [Unitary.conjStarAlgAut_apply, mul_add, add_mul, ← mul_kronecker_mul,
    mul_one, Unitary.coe_mul_star_self]
  simp only [Unitary.coe_star]

theorem diagonal_sum {n m : ℕ} (a : Fin n → ℂ) (c : Fin m → ℂ) :
    diagonal a ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
      (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ diagonal c =
      diagonal (fun p : Fin n × Fin m => a p.1 + c p.2) := by
  rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, ← diagonal_add]
  simp only [mul_one, one_mul]

end OMA.P_mo_47312

open OMA.P_mo_47312

theorem OMA.solution : type_of% @OMA.S_mo_47312.main := by
  intro n m hn hm A C hA hC h
  let U := hA.eigenvectorUnitary
  let V := hC.eigenvectorUnitary
  let a : Fin n → ℝ := hA.eigenvalues
  let c : Fin m → ℝ := hC.eigenvalues
  have ha : Unitary.conjStarAlgAut ℂ _ (star U) A = diagonal (fun i => (a i : ℂ)) :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have hc : Unitary.conjStarAlgAut ℂ _ (star V) C = diagonal (fun j => (c j : ℂ)) :=
    hC.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag : (diagonal (fun p : Fin n × Fin m => (a p.1 : ℂ) + (c p.2 : ℂ))).PosSemidef := by
    have hconj := h.conjTranspose_mul_mul_same
      ((↑U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (↑V : Matrix (Fin m) (Fin m) ℂ))
    have heq := conjugate_sum (star U) (star V) A C
    rw [ha, hc, diagonal_sum] at heq
    simp only [star_star] at heq
    rw [conjTranspose_kronecker, ← star_eq_conjTranspose, ← star_eq_conjTranspose] at hconj
    exact heq ▸ hconj
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let a' : Fin n → ℂ := fun k => ((a k - a i : ℝ) : ℂ)
  let c' : Fin m → ℂ := fun j => ((c j + a i : ℝ) : ℂ)
  have hpa : (diagonal a').PosSemidef := posSemidef_diagonal_iff.mpr fun k =>
    Complex.zero_le_real.mpr (sub_nonneg.mpr (hi k (Finset.mem_univ k)))
  have hpc : (diagonal c').PosSemidef := posSemidef_diagonal_iff.mpr fun j => by
    have hj := hdiag.diag_nonneg (i := (i, j))
    simpa only [diagonal_apply_eq, c', Complex.ofReal_add, add_comm] using hj
  let A' := Unitary.conjStarAlgAut ℂ _ U (diagonal a')
  let C' := Unitary.conjStarAlgAut ℂ _ V (diagonal c')
  refine ⟨A', C', ?_, ?_, ?_⟩
  · simpa only [A', Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose]
      using hpa.mul_mul_conjTranspose_same (↑U : Matrix (Fin n) (Fin n) ℂ)
  · simpa only [C', Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose]
      using hpc.mul_mul_conjTranspose_same (↑V : Matrix (Fin m) (Fin m) ℂ)
  · have hd :
        diagonal a' ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
          (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ diagonal c' =
        diagonal (fun i => (a i : ℂ)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
          (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ diagonal (fun j => (c j : ℂ)) := by
      rw [diagonal_sum, diagonal_sum]
      congr 1
      funext p
      simp only [a', c', Complex.ofReal_sub, Complex.ofReal_add]
      ring
    change A' ⊗ₖ 1 + 1 ⊗ₖ C' = A ⊗ₖ 1 + 1 ⊗ₖ C
    rw [show A' ⊗ₖ 1 + 1 ⊗ₖ C' = _ from (conjugate_sum U V (diagonal a') (diagonal c')).symm,
      hd, conjugate_sum]
    exact congrArg₂ (fun X Y => X ⊗ₖ 1 + 1 ⊗ₖ Y) hA.spectral_theorem.symm
      hC.spectral_theorem.symm
