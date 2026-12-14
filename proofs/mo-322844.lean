import OMAStatements.S_mo_322844
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Star.BigOperators

open OMA.S_mo_322844

theorem OMA.solution : type_of% @OMA.S_mo_322844.main := by
  intro H _ Γ _ f
  constructor
  · intro a b x y
    unfold automorphicKernel
    apply Fintype.sum_equiv ((Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b))
    intro g
    change f (((a : H) * x)⁻¹ * (g : H) * ((b : H) * y)) =
      f (x⁻¹ * (↑(a⁻¹ * g * b) : H) * y)
    simp only [mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  · intro hf x y
    unfold automorphicKernel
    rw [star_sum]
    apply Fintype.sum_equiv (Equiv.inv Γ)
    intro g
    change f (y⁻¹ * (g : H) * x) = star (f (x⁻¹ * (↑(g⁻¹) : H) * y))
    rw [← hf]
    simp only [Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
