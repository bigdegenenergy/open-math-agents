import OMAStatements.S_mo_396645

open OMA.S_mo_396645

theorem OMA.solution : type_of% @OMA.S_mo_396645.main := by
  intro z hz t
  have h : z.im ≤ ‖z - (t : ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.im_le_norm (z - (t : ℂ))
  exact ⟨h, norm_pos_iff.mp (lt_of_lt_of_le hz h)⟩
