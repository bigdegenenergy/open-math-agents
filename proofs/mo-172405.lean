import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A x hx
  have h1 : x * x⁻¹ ∈ A * A⁻¹ := Set.mul_mem_mul hx (by simp [hx])
  have h2 : x * x⁻¹ * x = x := by simp
  rw [← h2]
  exact Set.mul_mem_mul h1 hx
