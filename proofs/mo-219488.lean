import OMAStatements.S_mo_219488

open OMA.S_mo_219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Matrix.sub_apply]
  simp only [Matrix.mul_apply]
  simp only [Fin.sum_univ_two]
  simp only [symmetricMatrix, ones, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
