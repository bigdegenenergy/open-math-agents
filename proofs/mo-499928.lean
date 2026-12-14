import OMAStatements.S_mo_499928

open OMA.S_mo_499928

theorem OMA.solution : type_of% @OMA.S_mo_499928.main := by
  intro V _ _ a b ha hb
  let values (S : Submodule ℝ V) : Set ℝ :=
    {r | ∃ v ∈ S, v ≠ 0 ∧ r = a v v / b v v}
  have bounded (S : Submodule ℝ V) : BddBelow (values S) := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, _, hv, rfl⟩
    exact div_nonneg (ha v) (hb v hv).le
  have antitone (S T : Submodule ℝ V) (hST : S ≤ T)
      (hS : ∃ v ∈ S, v ≠ 0) : rayleighInf a b T ≤ rayleighInf a b S := by
    change sInf (values T) ≤ sInf (values S)
    refine csInf_le_csInf (bounded T) ?_ ?_
    · obtain ⟨v, hvS, hv⟩ := hS
      exact ⟨a v v / b v v, v, hvS, hv, rfl⟩
    · rintro r ⟨v, hvS, hv, hr⟩
      exact ⟨v, hST hvS, hv, hr⟩
  refine ⟨fun S hS => antitone S ⊤ le_top hS, antitone, ?_⟩
  intro S u μ huS hu heigen
  change sInf (values S) ≤ μ
  refine csInf_le (bounded S) ⟨u, huS, hu, ?_⟩
  rw [heigen u huS, mul_div_cancel_right₀ μ (hb u hu).ne']
