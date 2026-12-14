import OMAStatements.S_mo_402240
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open OMA.S_mo_402240
open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_402240.main := by
  intro n u hu
  have hne : u ≠ 0 := by
    intro h
    simp [h] at hu
  have href : householder u = (ℝ ∙ u)ᗮ.reflection.toLinearMap := by
    apply LinearMap.ext
    intro v
    change v - (2 * inner ℝ u v) • u = (ℝ ∙ u)ᗮ.reflection v
    rw [reflection_orthogonal_apply, reflection_singleton_apply]
    simp [hu, neg_sub, two_smul, two_mul, add_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    change v - (2 * inner ℝ (-u) v) • (-u) = v - (2 * inner ℝ u v) • u
    simp [inner_neg_left, mul_neg, neg_smul]
  · intro v
    rw [href]
    exact (ℝ ∙ u)ᗮ.reflection.norm_map v
  · rw [href]
    apply LinearMap.ext
    intro v
    exact reflection_reflection (ℝ ∙ u)ᗮ v
  · rw [href, det_reflection, orthogonal_orthogonal, finrank_span_singleton hne, pow_one]
