import OMAStatements.S_mo_109096
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

open OMA.S_mo_109096

theorem OMA.solution : type_of% @OMA.S_mo_109096.main := by
  intro n S p hp
  dsimp only
  have hhalf (x q : EuclideanSpace ℝ (Fin n)) :
      dist x p ≤ dist x q ↔ inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    constructor <;> intro h <;> linarith
  have hcell :
      {x | ∀ q ∈ S, dist x p ≤ dist x q} =
        ⋂ q ∈ S, {x | inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, hhalf]
  refine ⟨hcell, ?_⟩
  rw [hcell]
  have hclosed (q : EuclideanSpace ℝ (Fin n)) :
      IsClosed {x | inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} := by
    simp only [real_inner_comm (q - p), ← innerSL_apply_apply ℝ]
    exact isClosed_le (innerSL ℝ (q - p)).continuous continuous_const
  have hconvex (q : EuclideanSpace ℝ (Fin n)) :
      Convex ℝ {x | inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} := by
    simp only [real_inner_comm (q - p), ← innerSL_apply_apply ℝ]
    exact convex_halfSpace_le (innerSL ℝ (q - p)).toLinearMap.isLinear _
  exact ⟨isClosed_iInter fun q => isClosed_iInter fun _ => hclosed q,
    convex_iInter fun q => convex_iInter fun _ => hconvex q⟩
