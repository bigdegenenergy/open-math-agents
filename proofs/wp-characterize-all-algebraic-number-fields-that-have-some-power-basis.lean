import OMAStatements.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis

open OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis

theorem OMA.solution : type_of% @OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis.main := by
  intro n hn
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast (Nat.ne_of_gt hn)⟩
  letI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := CyclotomicField.isCyclotomicExtension _ _
  have h := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  refine ⟨h.integralPowerBasis, ?_, h.integralPowerBasis_dim⟩
  rw [h.integralPowerBasis_gen]
  exact h
