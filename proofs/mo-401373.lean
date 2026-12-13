import OMAStatements.S_mo_401373
import Mathlib.RingTheory.Coalgebra.Convolution

open OMA.S_mo_401373

theorem OMA.solution : type_of% @OMA.S_mo_401373.main := by
  intro R _ H _ _ S₁ S₂ h₁ h₂
  have hl : WithConv.toConv S₁ * WithConv.toConv (LinearMap.id : H →ₗ[R] H) = 1 := by
    exact congrArg WithConv.toConv h₁
  have hr : WithConv.toConv (LinearMap.id : H →ₗ[R] H) * WithConv.toConv S₂ = 1 := by
    exact congrArg WithConv.toConv h₂
  exact congrArg WithConv.ofConv (left_inv_eq_right_inv hl hr)
