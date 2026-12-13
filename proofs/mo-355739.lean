import OMAStatements.S_mo_355739
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

open OMA.S_mo_355739 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_355739.main := by
  intro n A lam hlam hsym hbounds
  have self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have ker (v : Fin n → ℝ) (hv : A *ᵥ v = 0) : v = 0 := by
    have h := (hbounds v).1
    rw [hv, dotProduct_zero] at h
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right h hlam) (self_nonneg v)
  have hdet : IsUnit A.det := by
    apply (Matrix.isUnit_iff_isUnit_det A).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    apply sub_eq_zero.mp
    apply ker
    rw [Matrix.mulVec_sub, huv, sub_self]
  refine ⟨hdet, by rw [Matrix.transpose_nonsing_inv, hsym], ?_⟩
  intro y
  let x := A⁻¹ *ᵥ y
  change lam * (y ⬝ᵥ y) ≤ y ⬝ᵥ x ∧ y ⬝ᵥ x ≤ lam⁻¹ * (y ⬝ᵥ y)
  have hxy : A *ᵥ x = y := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hcross : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ y := by
    simpa only [hsym, hxy] using Matrix.dotProduct_transpose_mulVec A x y
  have hcomm : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm _ _
  have hcancel : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  constructor
  · have hpos (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) :=
      (mul_nonneg hlam.le (self_nonneg v)).trans (hbounds v).1
    have hquad := hpos (x - lam • y)
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy, hcross, hcomm] at hquad
    have hupper := mul_le_mul_of_nonneg_left (hbounds y).2 (mul_self_nonneg lam)
    rw [show (lam * lam) * (lam⁻¹ * (y ⬝ᵥ y)) = lam * (y ⬝ᵥ y) by
      rw [mul_assoc lam lam _, ← mul_assoc lam lam⁻¹ _, hcancel, one_mul]] at hupper
    linarith only [hquad, hupper]
  · have hquad := self_nonneg (y - lam • x)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hcomm] at hquad
    have hlower := mul_le_mul_of_nonneg_left (hbounds x).1 hlam.le
    rw [hxy, hcomm] at hlower
    apply (mul_le_mul_iff_right₀ hlam).mp
    rw [← mul_assoc, hcancel, one_mul]
    linarith only [hquad, hlower]
