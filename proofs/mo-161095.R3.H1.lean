import OMAReductions.R_mo_161095_R3

-- Reduction credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_161095_R3.H1 := by
  intro c a b p q hab hpq hprod
  rcases hab with ⟨_, hab_order, hab_eq⟩
  rcases hpq with ⟨_, hpq_order, hpq_eq⟩
  have hc : c ≠ 0 := by
    intro h
    simp [h] at hab_eq
  have hmul : a * b = p * q := mul_right_cancel₀ hc hprod
  have hsum : a + b = p + q := by
    apply mul_right_cancel₀ hc
    rw [hab_eq, hpq_eq, hmul]
  have hsumZ : (a : ℤ) + (b : ℤ) = (p : ℤ) + (q : ℤ) := by
    exact_mod_cast hsum
  have hmulZ : (a : ℤ) * (b : ℤ) = (p : ℤ) * (q : ℤ) := by
    exact_mod_cast hmul
  -- The integer a is a root of the polynomial with roots p and q.
  have hroot : ((a : ℤ) - (p : ℤ)) * ((a : ℤ) - (q : ℤ)) = 0 := by
    linear_combination (a : ℤ) * hsumZ - hmulZ
  have hap : a = p := by
    rcases mul_eq_zero.mp hroot with h | h
    · exact_mod_cast (sub_eq_zero.mp h)
    · have haq : a = q := by exact_mod_cast (sub_eq_zero.mp h)
      omega
  have hbq : b = q := by omega
  rw [hap, hbq]
