import OMAStatements.S_mo_387402

open OMA.S_mo_387402
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro E _ _ n df dg η
  constructor
  · rintro (rfl | rfl) <;> norm_num
  · intro hn hort hPDE
    have hnReal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff : ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) ≠ 0 := by
      apply div_ne_zero
      · linarith
      · exact mul_ne_zero (by norm_num) (by linarith)
    have hinner := (mul_eq_zero.mp hPDE).resolve_left hcoeff
    rw [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, hort,
      add_zero, sub_eq_zero] at hinner
    have hhalf : ‖(1 / 2 : ℝ) • dg‖ = (1 / 2 : ℝ) * ‖dg‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hsphere : ‖df - (1 / 2 : ℝ) • dg‖ = (1 / 2 : ℝ) * ‖dg‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
      rw [norm_sub_sq_real, real_inner_smul_right, hhalf, ← hinner]
      ring
    have hbound : ‖df‖ ≤ ‖dg‖ := by
      have htriangle := norm_add_le (df - (1 / 2 : ℝ) • dg) ((1 / 2 : ℝ) • dg)
      rw [sub_add_cancel, hsphere, hhalf] at htriangle
      linarith
    refine ⟨hinner, hsphere, hbound, ⟨?_, fun h => congrArg norm h⟩, ?_⟩
    · intro heq
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [norm_sub_sq_real, ← hinner, ← heq]
      ring
    · intro hzero
      have hnorm : ‖df‖ ≤ 0 := by simpa [hzero] using hbound
      exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
