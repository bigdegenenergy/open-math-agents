import OMAReductions.R_mo_99300_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_99300_R1.H1 := by
  intro c hc
  have h : |Real.pi - 355 / 113| < ((1 : ℝ) / 290) / (113 : ℝ) ^ 2 := by
    apply abs_lt.mpr
    constructor
    · linarith only [Real.pi_gt_d20]
    · linarith only [Real.pi_lt_d20]
  exact h.trans_le (div_le_div_of_nonneg_right hc (sq_nonneg (113 : ℝ)))
