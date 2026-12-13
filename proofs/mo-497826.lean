import OMAStatements.S_mo_497826
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

open OMA.S_mo_497826
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_497826.main := by
  intro G V _ _ _ _ _ _ ρ
  let evaluation (Φ : V) : G →ₗ[ℝ] V :=
    { toFun := fun ξ => ρ ξ Φ
      map_add' := by intro ξ η; simp
      map_smul' := by intro r ξ; simp }
  let μ (Φ : V) : V →ₗ[ℝ] G := (evaluation Φ).adjoint
  have pairing (Φ : V) (ξ : G) (w : V) : ⟪ξ, μ Φ w⟫ = ⟪ρ ξ Φ, w⟫ :=
    (evaluation Φ).adjoint_inner_right ξ w
  refine ⟨μ, pairing, ?_, ?_, ?_, ?_⟩
  · intro Φ μ' h
    apply LinearMap.ext
    intro w
    apply ext_inner_left ℝ
    intro ξ
    rw [h, pairing]
  · intro Φ w α
    rw [pairing]
    have h : HasDerivAt (fun t : ℝ => w + t • ρ α Φ) (ρ α Φ) 0 := by
      have hsmul := (hasDerivAt_id' (0 : ℝ)).smul_const (ρ α Φ)
      simpa only [one_smul] using hsmul.const_add w
    have hsq := HasDerivAt.const_mul (1 / 2 : ℝ) h.norm_sq
    simpa only [zero_smul, add_zero, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_mul, real_inner_comm (ρ α Φ) w] using hsq
  · intro U_G U_V h Φ w
    apply ext_inner_left ℝ
    intro x
    obtain ⟨ξ, rfl⟩ := U_G.surjective x
    rw [pairing, h, U_V.inner_map_map, U_G.inner_map_map, pairing]
  · intro h Φ
    apply ext_inner_left ℝ
    intro ξ
    rw [pairing, inner_zero_right]
    have hskew := h ξ Φ Φ
    rw [real_inner_comm (ρ ξ Φ) Φ] at hskew
    linarith
