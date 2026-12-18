import OMAStatements.S_mo_100844

open OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  dsimp only
  constructor
  · exact Matrix.det_transvection_of_ne (0 : Fin 4) 1 (by decide) t
  · have ht : (Matrix.transvection (0 : Fin 4) 1 t).transpose =
        Matrix.transvection 1 0 t := by
      simp only [Matrix.transvection, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_single]
    rw [ht]
    simp (disch := decide) only [pf, Matrix.mul_transvection_apply_of_ne,
      Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne]
    change (a + t * 0) * f - (b + t * d) * e + (c + t * e) * d =
      a * f - b * e + c * d
    ring
