import OMAStatements.S_mo_83004

open OMA.S_mo_83004 Filter

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb he
  constructor
  · intro hxy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hsmall := (tendsto_order.mp he).2 (|x - y| / 4) (by linarith)
    filter_upwards [hsmall] with n hn
    have h₁ := abs_sub_le x (a n : ℝ) y
    have h₂ := abs_sub_le (a n : ℝ) (b n : ℝ) y
    rw [abs_sub_comm (b n : ℝ) y] at h₂
    have hsep : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      linarith [ha n, hb n]
    exact_mod_cast hsep
  · intro hsep hxy
    obtain ⟨n, hn⟩ := eventually_atTop.mp hsep
    have hstrict : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      exact_mod_cast hn n le_rfl
    have htri := abs_sub_le (a n : ℝ) y (b n : ℝ)
    rw [abs_sub_comm (a n : ℝ) y] at htri
    rw [hxy] at ha
    linarith [ha n, hb n]
