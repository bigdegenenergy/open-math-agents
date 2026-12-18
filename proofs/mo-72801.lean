import OMAStatements.S_mo_72801

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ hx hy
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr hy⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
