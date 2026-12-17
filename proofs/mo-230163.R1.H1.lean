import OMAReductions.R_mo_230163_R1

-- Credit: @bigdegenenergy.

open scoped ComplexConjugate
open MeasureTheory

private theorem two_mode_pointwise (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) + Complex.exp ((y : ℂ) * Complex.I)‖ ^ 2 =
      2 + 2 * Real.cos (x - y) := by
  have hconj : conj ((y : ℂ) * Complex.I) = -((y : ℂ) * Complex.I) := by
    simp
  have harg : (x : ℂ) * Complex.I + -((y : ℂ) * Complex.I) =
      ((x - y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcross : (Complex.exp ((x : ℂ) * Complex.I) *
      conj (Complex.exp ((y : ℂ) * Complex.I))).re = Real.cos (x - y) := by
    rw [← Complex.exp_conj, hconj, ← Complex.exp_add, harg, Complex.exp_ofReal_mul_I_re]
  rw [Complex.sq_norm, Complex.normSq_add, hcross,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  norm_num

private theorem cosine_mode_integral (d T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.cos (t * d)) =
      if d = 0 then T else Real.sin (T * d) / d := by
  by_cases hd : d = 0
  · subst d
    simp [intervalIntegral.integral_const]
  · rw [if_neg hd, intervalIntegral.integral_comp_mul_right (f := Real.cos) hd]
    rw [integral_cos]
    simp [div_eq_mul_inv, mul_comm]

theorem OMA.solution : OMA.R_mo_230163_R1.H1 := by
  intro a b T
  have hc : Continuous (fun t : ℝ => Real.cos (t * (a - b))) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  calc
    _ = ∫ t in (0 : ℝ)..T, (2 : ℝ) + 2 * Real.cos (t * (a - b)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [two_mode_pointwise, mul_sub]
    _ = 2 * T + 2 * (∫ t in (0 : ℝ)..T, Real.cos (t * (a - b))) := by
      have h₂ : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
      have hi : IntervalIntegrable (fun t : ℝ => 2 * Real.cos (t * (a - b)))
          volume 0 T := (h₂.mul hc).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (h₂.intervalIntegrable 0 T) hi,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [smul_eq_mul, mul_comm]
    _ = _ := by simp only [cosine_mode_integral, sub_eq_zero]
