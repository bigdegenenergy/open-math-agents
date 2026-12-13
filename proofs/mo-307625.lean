import OMAStatements.S_mo_307625
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.NormNum

open OMA.S_mo_307625
open scoped TensorProduct

namespace OMA.P_mo_307625

lemma fixed_neg_dim {V : Type*} [AddCommGroup V] [Module ℂ V] :
    Module.finrank ℂ (LinearMap.ker (-LinearMap.id - LinearMap.id : V →ₗ[ℂ] V)) = 0 := by
  have hker : LinearMap.ker (-LinearMap.id - LinearMap.id : V →ₗ[ℂ] V) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : -x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    have hz : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      calc
        x + x = x + -x := congrArg (x + ·) hx'.symm
        _ = 0 := add_neg_cancel x
    simpa using (smul_eq_zero.mp hz).resolve_left (by norm_num)
  rw [hker, finrank_bot]

lemma fixed_id_dim {V : Type*} [AddCommGroup V] [Module ℂ V] :
    Module.finrank ℂ (LinearMap.ker (LinearMap.id - LinearMap.id : V →ₗ[ℂ] V)) =
      Module.finrank ℂ V := by
  rw [sub_self, LinearMap.ker_zero, finrank_top]

lemma fixed_zero_left {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] [Module.Finite ℂ U] [Module.Finite ℂ V]
    (f : U →ₗ[ℂ] U) (g : V →ₗ[ℂ] V) (h : Module.finrank ℂ U = 0) :
    Module.finrank ℂ (LinearMap.ker (TensorProduct.map f g - LinearMap.id)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    _ ≤ Module.finrank ℂ (U ⊗[ℂ] V) := Submodule.finrank_le _
    _ = 0 := by rw [Module.finrank_tensorProduct, h, zero_mul]

lemma tensor_id_neg (U V : Type*) [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] :
    TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (-LinearMap.id : V →ₗ[ℂ] V) =
      -LinearMap.id := by
  apply TensorProduct.ext'
  intro u v
  simp [TensorProduct.tmul_neg]

lemma tensor_neg_id (U V : Type*) [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] :
    TensorProduct.map (-LinearMap.id : U →ₗ[ℂ] U) (LinearMap.id : V →ₗ[ℂ] V) =
      -LinearMap.id := by
  apply TensorProduct.ext'
  intro u v
  simp [TensorProduct.neg_tmul]

lemma tensor_neg_neg (U V : Type*) [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] :
    TensorProduct.map (-LinearMap.id : U →ₗ[ℂ] U) (-LinearMap.id : V →ₗ[ℂ] V) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro u v
  simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

end OMA.P_mo_307625

open OMA.P_mo_307625

theorem OMA.solution : type_of% @OMA.S_mo_307625.main := by
  constructor
  · intro K E i j hi hfree hj
    constructor
    · intro p
      exact Prod.ext (hi p.1) (hj p.2)
    · intro p hp
      exact hfree p.1 (congrArg Prod.fst hp)
  · intro HB _ _ _ HE _ _ _ hB0 hB1 hB2 hE0 hE1 iB iE hiB0 hiB2 hiE0 hiE1
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hiB0, hiE0, TensorProduct.map_id, fixed_id_dim, Module.finrank_tensorProduct, hB0, hE0]
    · rw [fixed_zero_left _ _ hB1, hiB0, hiE1, tensor_id_neg, fixed_neg_dim, zero_add]
    · rw [fixed_zero_left _ _ hB1, hiB2, hiE0, tensor_neg_id, fixed_neg_dim, add_zero]
    · rw [hiB2, hiE1, tensor_neg_neg, fixed_id_dim, Module.finrank_tensorProduct, hB2, hE1]
