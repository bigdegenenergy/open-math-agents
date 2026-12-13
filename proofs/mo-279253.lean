import OMAStatements.S_mo_279253
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_279253
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ hcard
  classical
  refine ⟨fun x => (Fintype.card G : k)⁻¹ • ∑ g : G, g • x, ?_, ?_, ?_, ?_⟩
  · intro x g
    rw [smul_comm g, Finset.smul_sum]
    simp only [← mul_smul]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => h • x))
  · intro a ha
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, ← mul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro x y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    simp only [smul_mul', ha, ← Finset.mul_sum, Algebra.mul_smul_comm]
