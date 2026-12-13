import OMAReductions.R_mo_332387_R1

-- Credit: @bigdegenenergy

open MeasureTheory

theorem OMA.solution : OMA.R_mo_332387_R1.H1 := by
  intro t ht ht1
  -- The open-interval comparisons ignore the endpoints, including x = 0.
  have hleft : Set.EqOn (fun x : ℝ => min 1 (t / x)) (fun _ => 1) (Set.uIoo 0 t) := by
    rw [Set.uIoo_of_le ht.le]
    intro x hx
    exact min_eq_left ((le_div_iff₀ hx.1).2 (by simpa using hx.2.le))
  have hright : Set.EqOn (fun x : ℝ => min 1 (t / x)) (fun x => t / x) (Set.uIoo t 1) := by
    rw [Set.uIoo_of_le ht1]
    intro x hx
    exact min_eq_right ((div_le_iff₀ (ht.trans hx.1)).2 (by simpa using hx.1.le))
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t :=
    intervalIntegrable_const
  have hdiv : IntervalIntegrable (fun x : ℝ => t / x) volume t 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht1
    exact continuousOn_const.div continuousOn_id (fun _ hx => (ht.trans_le hx.1).ne')
  calc
    (∫ x in (0 : ℝ)..1, min 1 (t / x)) =
        (∫ x in (0 : ℝ)..t, min 1 (t / x)) + ∫ x in t..1, min 1 (t / x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hconst.congr_uIoo hleft.symm) (hdiv.congr_uIoo hright.symm)).symm
    _ = (∫ _ in (0 : ℝ)..t, (1 : ℝ)) + ∫ x in t..1, t / x :=
      congrArg₂ (· + ·) (intervalIntegral.integral_congr_uIoo hleft)
        (intervalIntegral.integral_congr_uIoo hright)
    _ = t + t * Real.log (1 / t) := by
      simp [div_eq_mul_inv, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ht zero_lt_one]
    _ = t * (1 - Real.log t) := by
      rw [one_div, Real.log_inv]
      ring
