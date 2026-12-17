import OMAStatements.S_mo_188

open OMA.S_mo_188

theorem OMA.solution : type_of% @OMA.S_mo_188.main := by
  intro R _ n A P
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring
