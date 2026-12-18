import OMAStatements.S_mo_372469

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hs : ⟪v, v⟫_ℝ = ‖v‖ * ‖v‖ := real_inner_self_eq_norm_mul_norm v
  refine ⟨?_, ?_⟩
  · rw [hs, div_self (mul_ne_zero hn hn), Real.arccos_one]
  · rw [inner_neg_right, norm_neg, hs, neg_div_self (mul_ne_zero hn hn), Real.arccos_neg_one]
