import OMAStatements.S_mo_134483

open OMA.S_mo_134483

theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  intro V _ _ n v hn hv
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hv
  exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).mp hv
