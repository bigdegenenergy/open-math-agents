import OMAStatements.S_mse_2069657

open OMA.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have hprod : j * (a * (1 - a)) = 432 := by
      field_simp [ha] at h
      exact ((div_eq_iff ha).1 h).symm
    have hj : j ≠ 0 := by
      rintro rfl
      norm_num at hprod
    apply (eq_div_iff hj).2
    linear_combination -4 * hprod
  · intro k hk
    let s := Real.sqrt (4 * k^2 - 1728^2)
    have hrad : 0 ≤ 4 * k^2 - 1728^2 := by
      nlinarith [mul_pos (show 0 < -864 - k by linarith)
        (show 0 < 864 - k by linarith)]
    have hs : s^2 = 4 * k^2 - 1728^2 := Real.sq_sqrt hrad
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsum : 2 * k + s < 0 := by
      by_contra! h
      have hp := mul_nonneg h (show 0 ≤ s - 2 * k by linarith)
      nlinarith only [hs, hp]
    have hd : 0 < d k := by
      change 0 < -(2 * k + s) / 1728
      linarith
    have hquad : (d k)^2 + (k / 432) * d k + 1 = 0 := by
      change (-(2 * k + s) / 1728)^2 + (k / 432) * (-(2 * k + s) / 1728) + 1 = 0
      linear_combination hs / 2985984
    refine ⟨hd, hquad, ?_⟩
    field_simp [ne_of_gt hd]
    linear_combination 432 * hquad
