import OMAReductions.R_mo_461354_R1

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_461354_R1.H1 := by
  intro f p x hf hx hroot
  by_cases h : x ≤ p - x
  · rw [min_eq_left h]
    exact ⟨by omega, hroot⟩
  · rw [min_eq_right (by omega : p - x ≤ x)]
    refine ⟨by omega, ?_⟩
    have hdiff : ((p - x : ℕ) : ℤ) - (-(x : ℤ)) = (p : ℤ) := by
      rw [Nat.cast_sub hx.le]
      ring
    have hshift := Polynomial.sub_dvd_eval_sub ((p - x : ℕ) : ℤ) (-(x : ℤ)) f
    have he : f.eval (-(x : ℤ)) = f.eval (x : ℤ) := hf (x : ℤ)
    rw [hdiff, he] at hshift
    simpa only [sub_add_cancel] using dvd_add hshift hroot
