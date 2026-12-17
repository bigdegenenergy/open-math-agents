import OMAStatements.S_mo_353186

open OMA.S_mo_353186

theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, hC, hid⟩
  have key : ∀ t, (LinearMap.range (C t)).FG := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa using Submodule.fg_bot
    | tmul v w =>
      refine Submodule.FG.of_le (Submodule.fg_span_singleton v) ?_
      rintro _ ⟨x, rfl⟩
      rw [hC]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.FG.of_le (ha.sup hb) (LinearMap.range_add_le _ _)
  have h := key (coev 1)
  rw [hid, LinearMap.range_id] at h
  have : Module.Finite ℚ (ℕ →₀ ℚ) := ⟨h⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ
