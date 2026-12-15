import OMAStatements.S_mo_340248

open OMA.S_mo_340248

-- Credit: @bigdegenenergy
-- The relative triviality hypothesis gives a Cartier divisor on the base.
-- Its integrality follows from its local equations, not from its pullback.
theorem OMA.solution : type_of% @OMA.S_mo_340248.main := by
  intro k _ _ _ X Z f hf _ _ _ _ ωX ωZ KX Δ KZ B _ _ _ _ I hI hTrivial
  obtain ⟨G, P, hPull, hPrincipal⟩ := hTrivial
  let M : Divisor Z.scheme := (I : ℚ)⁻¹ • G - (KZ + B)
  have hIq : (I : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hI)
  have hScale : I • (KZ + B + M) = G := by
    change I • (KZ + B + ((I : ℚ)⁻¹ • G - (KZ + B))) = G
    rw [add_comm (KZ + B), sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, mul_inv_cancel₀ hIq, one_smul]
  have hIntegral : IntegralDivisor G := by
    intro z
    obtain ⟨r, _, hOrder⟩ := hPull.1 z.val
    obtain ⟨m, _, _, hm, _, _⟩ := hOrder z (by rfl)
    exact ⟨m, hm⟩
  refine ⟨M, ⟨I, P, hI, ?_, hPrincipal⟩, ?_⟩
  · rw [hScale]
    exact hPull
  · rw [hScale]
    exact hIntegral
