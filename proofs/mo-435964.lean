import OMAStatements.S_mo_435964

open OMA.S_mo_435964
open Filter MeasureTheory Set

namespace OMA.P_mo_435964

theorem evaluate (ξ x r : ℝ) (hs : 0 < x ^ 2 + r ^ 2) :
    timeIntegral ξ x r = Real.exp (ξ * x) / (x ^ 2 + r ^ 2) := by
  let a : ℝ := (x ^ 2 + r ^ 2) / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hexp : (∫ t : ℝ in Ioi 0, Real.exp (-(a * t))) = a⁻¹ := by
    simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using
      (integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t)) 0 ha)
  calc
    timeIntegral ξ x r =
        ∫ t : ℝ in Ioi 0, (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
          ((Real.exp (ξ * x) / 4) * Real.exp (-(a * t ^ (-1 : ℝ)))) := by
      unfold timeIntegral
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
      have ht' : 0 < t := ht
      have he : -(x ^ 2 + r ^ 2) / (4 * t) = -(a * t⁻¹) := by
        dsimp [a]
        field_simp [ht'.ne'] <;> ring
      rw [heatKernel, Real.rpow_neg_one, he, show (-1 : ℝ) - 1 = -2 by norm_num,
        Real.rpow_neg ht'.le, Real.rpow_two, smul_eq_mul]
      rw [abs_neg, abs_one]
      ring
    _ = ∫ t : ℝ in Ioi 0, (Real.exp (ξ * x) / 4) * Real.exp (-(a * t)) :=
      integral_comp_rpow_Ioi (p := -1)
        (fun t : ℝ ↦ (Real.exp (ξ * x) / 4) * Real.exp (-(a * t))) (by norm_num)
    _ = Real.exp (ξ * x) / (x ^ 2 + r ^ 2) := by
      rw [integral_const_mul, hexp]
      dsimp [a]
      field_simp [hs.ne'] <;> ring

theorem grow (ξ r : ℝ) (hξ : 0 < ξ) :
    Tendsto (fun x ↦ timeIntegral ξ x r) atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ Real.exp (ξ * x) / x ^ 2) atTop atTop := by
    simpa only [Real.rpow_two] using tendsto_exp_mul_div_rpow_atTop 2 ξ hξ
  refine tendsto_atTop_mono' _ ?_ (h.const_mul_atTop (show 0 < (2 : ℝ)⁻¹ by norm_num))
  filter_upwards [eventually_ge_atTop |r|, eventually_gt_atTop (0 : ℝ)] with x hr hx
  have hsq : r ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs r]
    gcongr
  have hd : 0 < x ^ 2 + r ^ 2 := by positivity
  rw [evaluate ξ x r hd]
  calc
    (2 : ℝ)⁻¹ * (Real.exp (ξ * x) / x ^ 2) =
        Real.exp (ξ * x) / (2 * x ^ 2) := by ring
    _ ≤ Real.exp (ξ * x) / (x ^ 2 + r ^ 2) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hd (by linarith)

end OMA.P_mo_435964

theorem OMA.solution : type_of% @OMA.S_mo_435964.main := by
  refine ⟨OMA.P_mo_435964.evaluate, OMA.P_mo_435964.grow, ?_⟩
  intro ξ r hξ
  have h := (OMA.P_mo_435964.grow (-ξ) r (neg_pos.mpr hξ)).comp
    (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ ↦ -x) atBot atTop)
  convert h using 1
  funext x
  simp [Function.comp_def, timeIntegral, heatKernel]
