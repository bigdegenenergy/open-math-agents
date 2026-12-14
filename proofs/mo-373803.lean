import OMAStatements.S_mo_373803
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_mo_373803

theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  constructor
  · intro V _ _ _ _ T
    exact Module.End.exists_eigenvalue T
  · let T : Module.End ℝ (Fin 2 → ℝ) :=
      LinearMap.pi fun i => if i = 0 then -(LinearMap.proj 1) else LinearMap.proj 0
    refine ⟨T, ?_⟩
    intro μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have h₀ : -(x 1) = μ * x 0 := by
      have h := congrFun hx.apply_eq_smul (0 : Fin 2)
      simpa [T, LinearMap.pi_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] using h
    have h₁ : x 0 = μ * x 1 := by
      have h := congrFun hx.apply_eq_smul (1 : Fin 2)
      simpa [T, LinearMap.pi_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] using h
    have hp : (μ ^ 2 + 1) * x 0 = 0 := by
      linear_combination h₁ - μ * h₀
    have hz₀ : x 0 = 0 :=
      (mul_eq_zero.mp hp).resolve_left (by nlinarith [sq_nonneg μ])
    have hz₁ : x 1 = 0 := by simpa [hz₀] using h₀
    apply hx.2
    funext i
    fin_cases i
    · exact hz₀
    · exact hz₁
