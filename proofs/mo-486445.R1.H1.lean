import OMAReductions.R_mo_486445_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_486445

private theorem code_im_zero (r : RatCode) : (rationalValue r).im = 0 := by
  simp [rationalValue, Complex.div_im, Complex.add_im]

private theorem linear_im (r : RatCode) (z : ℂ) :
    (polyValue [r, (1, 0)] z).im = z.im := by
  have h : rationalValue (1, 0) = 1 := by norm_num [rationalValue]
  simp [polyValue, h, Complex.add_im, code_im_zero]

private theorem multiplier_im (a b : RatCode) (k : ℕ) (z : ℂ) :
    (coefficient [[b, (1, 0)], [a]] k z).im = z.im := by
  have h : polyValue [a] z = rationalValue a := by simp [polyValue]
  simp [coefficient, h, Complex.add_im, Complex.mul_im, code_im_zero, linear_im]

theorem OMA.solution : OMA.R_mo_486445_R1.H1 := by
  intro a b c P h n z hz
  induction n with
  | zero =>
    have h0 : P 0 z = polyValue [c, (1, 0)] z := h.1 ⟨0, Nat.zero_lt_succ 0⟩ z
    have him := congrArg Complex.im (h0.symm.trans hz)
    simpa [linear_im] using him
  | succ n ih =>
    have hs := h.2 n z
    change P (n + 1) z = ∑ i : Fin 1,
      coefficient ([[[b, (1, 0)], [a]]].getD i.val []) (n + 1 + 1) z *
        P (n + i.val) z at hs
    have heq : P (n + 1) z = coefficient [[b, (1, 0)], [a]] (n + 1 + 1) z * P n z := by
      simpa [Fin.sum_univ_one] using hs
    rcases mul_eq_zero.mp (heq.symm.trans hz) with hcoef | hprev
    · have him := congrArg Complex.im hcoef
      simpa [multiplier_im] using him
    · exact ih hprev
