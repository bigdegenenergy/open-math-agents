import OMAStatements.S_mo_90909
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex

open OMA.S_mo_90909

theorem OMA.solution : type_of% @OMA.S_mo_90909.main := by
  intro H _ _ S hS δ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [convex_iff_add_mem]
    intro x hx y hy u v hu hv huv
    rcases hx with ⟨hxNorm, hxSlabs⟩
    rcases hy with ⟨hyNorm, hySlabs⟩
    refine ⟨?_, ?_⟩
    · have hxBall : x ∈ Metric.closedBall (0 : H) 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hxNorm
      have hyBall : y ∈ Metric.closedBall (0 : H) 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyNorm
      have h := convex_iff_add_mem.mp (convex_closedBall (0 : H) 1)
        hxBall hyBall hu hv huv
      simpa only [Metric.mem_closedBall, dist_zero_right] using h
    · intro a ha
      change |inner ℝ (u • x + v • y) a| ≤ 1 - δ
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      calc
        _ ≤ u * (1 - δ) + v * (1 - δ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hxSlabs a ha) hu)
            (mul_le_mul_of_nonneg_left (hySlabs a ha) hv)
        _ = 1 - δ := by rw [← add_mul, huv, one_mul]
  · intro x hx
    exact ⟨by simpa only [norm_neg] using hx.1, fun a ha => by
      simpa only [inner_neg_left, abs_neg] using hx.2 a ha⟩
  · have hEq : truncBall S δ =
        {x : H | ‖x‖ ≤ 1} ∩ (⋂ a : S, {x : H | |inner ℝ x (a : H)| ≤ 1 - δ}) := by
      ext x
      simp [truncBall]
    rw [hEq]
    refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter ?_)
    intro a
    exact isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
  · intro x hx
    have hxNorm : ‖x‖ ≤ 1 - δ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    refine ⟨hxNorm.trans (sub_le_self _ ‹0 < δ›.le), ?_⟩
    intro a ha
    simpa only [hS a ha, mul_one] using (abs_real_inner_le_norm x a).trans
      (mul_le_mul_of_nonneg_right hxNorm (norm_nonneg a))
  · intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
