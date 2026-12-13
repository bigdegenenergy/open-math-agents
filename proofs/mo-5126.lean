import OMAStatements.S_mo_5126
import Mathlib.LinearAlgebra.TensorProduct.Map

open OMA.S_mo_5126
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_5126.main := by
  constructor
  · intro R _ V W _ _ _ _ A RA B RB w hA hB
    apply TensorProduct.ext'
    intro x y
    have hx : A (RA x) - w • RA x = x := by
      simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] using LinearMap.congr_fun hA x
    have hy : B (RB y) + w • RB y = y := by
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply] using LinearMap.congr_fun hB y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [sub_eq_iff_eq_add.mp hx, eq_sub_of_add_eq hy, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  · intro a b c r ha hb
    have hball : a ∈ Metric.ball c r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using ha
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z + b)⁻¹) (Metric.closedBall c r) := by
      intro z hz
      have hle : ‖z - c‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
      have hn : z + b ≠ 0 := by
        intro heq
        have hz' : z = -b := eq_neg_of_add_eq_zero_left heq
        rw [hz'] at hle
        exact (not_le_of_gt hb) hle
      exact ((differentiableAt_id.add_const b).inv hn).differentiableWithinAt
    have hf : DiffContOnCl ℂ (fun z : ℂ => (z + b)⁻¹) (Metric.ball c r) :=
      (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
    simpa only [smul_eq_mul] using hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hball
