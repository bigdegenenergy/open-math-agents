import OMAReductions.R_mse_2161989_R3

-- Credit: @bigdegenenergy

open OMA.S_mse_2161989 (f)

private theorem f_thirteen_gt_six : 6 < f 13 := by
  have h : (f 13) ∈ {b : ℕ | 0 < b ∧ IsSquare (13 * b ^ 2 + 1)} :=
    Nat.sInf_mem ⟨180, by
      change 0 < (180 : ℕ) ∧ IsSquare (13 * (180 : ℕ) ^ 2 + 1)
      exact ⟨by decide, ⟨649, by decide⟩⟩⟩
  change 0 < f 13 ∧ IsSquare (13 * f 13 ^ 2 + 1) at h
  by_contra! hle
  obtain ⟨hpos, hsq⟩ := h
  interval_cases f 13 <;> norm_num at hsq

theorem OMA.solution : OMA.R_mse_2161989_R3.H1 := by
  intro s _ hs
  obtain ⟨b, hb, hle, hsq⟩ := hs
  have hfb : f s ≤ b := Nat.sInf_le (show b ∈ {c : ℕ | 0 < c ∧
    IsSquare (s * c ^ 2 + 1)} from ⟨hb, hsq⟩)
  exact lt_of_le_of_lt (hfb.trans hle) f_thirteen_gt_six
