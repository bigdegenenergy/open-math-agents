import OMAStatements.S_mo_255022

open OMA.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z hy hx
  constructor
  · unfold S
    rw [show q * y * x = q * x * y by ring]
    field_simp [hx, hy] <;> ring
  · ac_rfl
