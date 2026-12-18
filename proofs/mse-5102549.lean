import OMAStatements.S_mse_5102549

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hperiod r hr hlower
  let d := Real.pi / 2
  have hshift (s : ℝ) : s + d + d = s + Real.pi := by
    dsimp [d]
    ring
  let f : ℝ → ℝ := fun s => rho (s + d) - rho s
  have hf : Continuous f :=
    (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hneg (s : ℝ) : f (s + d) = -f s := by
    change rho (s + d + d) - rho (s + d) = -(rho (s + d) - rho s)
    rw [hshift, hperiod]
    ring
  have hzero : 0 ∈ Set.range f := by
    have hd : f d = -f 0 := by simpa only [zero_add] using hneg 0
    rcases le_total (f 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h⟩ ⟨d, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨d, by linarith⟩ ⟨0, h⟩
  obtain ⟨t, ht⟩ := hzero
  have heq : rho (t + d) = rho t := sub_eq_zero.mp ht
  have hturn (s : ℝ) (hs : rho (s + d) = rho s) :
      point rho (s + d) = quarterTurn (point rho s) := by
    simp [point, quarterTurn, hs, d, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hfirst := hturn t heq
  have hsecond : point rho (t + Real.pi) = quarterTurn (point rho (t + d)) := by
    rw [← hshift t]
    exact hturn (t + d) (by rw [hshift, hperiod, heq])
  have hthird : point rho (t + 3 * Real.pi / 2) =
      quarterTurn (point rho (t + Real.pi)) := by
    have ha : t + 3 * Real.pi / 2 = t + Real.pi + d := by
      dsimp [d]
      ring
    rw [ha]
    apply hturn
    rw [show t + Real.pi + d = t + d + Real.pi by ring, hperiod, hperiod, heq]
  refine ⟨t, hfirst, hsecond, hthird, ?_⟩
  change 2 * r ^ 2 ≤ sqDist (point rho t) (point rho (t + d))
  rw [hfirst]
  have hdist : sqDist (point rho t) (quarterTurn (point rho t)) = 2 * (rho t) ^ 2 := by
    calc
      _ = 2 * (rho t) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
        unfold sqDist quarterTurn point
        ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hdist]
  gcongr
  exact hlower t
