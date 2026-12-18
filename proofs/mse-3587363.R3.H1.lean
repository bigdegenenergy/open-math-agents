import OMAReductions.R_mse_3587363_R3

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_mse_3587363_R3.H1 := by
  intro n k a b _ hb heq hw
  by_contra h
  obtain ⟨p, hp, hpk, hd, hnd⟩ := hw
  have hfac : p ^ 2 ∣ n.factorial :=
    Nat.dvd_factorial (pow_pos hp.pos 2) (by omega)
  have hpa : p ∣ a := hp.dvd_of_dvd_pow (by
    rw [← heq]
    exact dvd_add (dvd_trans (by simp [pow_two]) hfac) hd)
  have hpow : p ^ 2 ∣ a ^ b :=
    dvd_trans (pow_dvd_pow_of_dvd hpa 2) (pow_dvd_pow a hb)
  rw [← heq] at hpow
  apply hnd
  simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hpow hfac
