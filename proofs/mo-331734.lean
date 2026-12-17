import OMAStatements.S_mo_331734

open OMA.S_mo_331734

theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro k _ p _ _ f
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero k p, Polynomial.C_0, zero_mul, zero_mul]
