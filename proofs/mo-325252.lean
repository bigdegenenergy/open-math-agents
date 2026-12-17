import OMAStatements.S_mo_325252

open OMA.S_mo_325252

theorem OMA.solution : type_of% @OMA.S_mo_325252.main := by
  intro G A _ _ _ ρ g h a
  constructor
  · rw [map_one]
    rfl
  · rw [map_mul, LinearEquiv.mul_apply]
