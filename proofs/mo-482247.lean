import OMAStatements.S_mo_482247
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.Ring

open OMA.S_mo_482247
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_482247.main := by
  classical
  intro k V _ _ _ _ n hn B hB
  let a : Module.Basis (Fin n) k V := Module.finBasisOfFinrankEq k V hn
  let ev : (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k :=
    { toFun := fun w => w a
      invFun := fun x => x • a.det
      left_inv := fun w => (w.eq_smul_basis_det a).symm
      right_inv := fun x => by simp [AlternatingMap.smul_apply, a.det_self]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d (b : Module.Basis (Fin n) k V) := (LinearMap.BilinForm.toMatrix b B).det
  have hd (b : Module.Basis (Fin n) k V) : d b ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp (hB.toMatrix b)
  let scale : k ≃ₗ[k] k := LinearEquiv.smulOfNeZero k k (d a)⁻¹ (inv_ne_zero (hd a))
  refine ⟨((TensorProduct.congr ev ev).trans (TensorProduct.lid k k)).trans scale, ?_⟩
  intro b w₁ w₂
  have hw (w : V [⋀^Fin n]→ₗ[k] k) : w b = w a * (a.toMatrix b).det := by
    calc
      w b = (w a • a.det) b := congrArg (fun f : V [⋀^Fin n]→ₗ[k] k => f b)
        (w.eq_smul_basis_det a)
      _ = _ := by rw [AlternatingMap.smul_apply, a.det_apply, smul_eq_mul]
  have hdet : d b = (a.toMatrix b).det * d a * (a.toMatrix b).det := by
    dsimp [d]
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix a b B,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    scale, LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
  change (d a)⁻¹ * (w₁ a * w₂ a) = (w₁ b * w₂ b) / d b
  rw [eq_div_iff (hd b), hw w₁, hw w₂, hdet]
  field_simp [hd a]
  <;> ring
