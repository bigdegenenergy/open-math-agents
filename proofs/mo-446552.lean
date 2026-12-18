import OMAStatements.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (y : ℝ) - x ≤ |x - (y : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
  have h2 : (1 : ℝ) * |x - (y : ℝ)| ≤ n * |x - (y : ℝ)| :=
    mul_le_mul_of_nonneg_right hn' (abs_nonneg _)
  rw [one_mul] at h2
  linarith
