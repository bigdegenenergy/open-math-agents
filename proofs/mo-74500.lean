import OMAStatements.S_mo_74500

open OMA.S_mo_74500

theorem OMA.solution : type_of% @OMA.S_mo_74500.main := by
  intro A B M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β
  refine ⟨?_, fun h => h, fun h => h⟩
  intro h
  ext x
  have hx : x ∈ LinearMap.range α ↔ x ∈ LinearMap.ker β := by rw [h]
  simpa only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.restrictScalars_apply] using hx
