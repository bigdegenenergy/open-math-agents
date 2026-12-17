import OMAStatements.S_mo_350709

open OMA.S_mo_350709

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro n A P hA hP
  simpa only [hP.eq] using Matrix.isHermitian_mul_mul_conjTranspose P hA
