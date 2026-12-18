import OMAStatements.S_mo_280908

open OMA.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  unfold cr
  rw [mul_comm (b - c) (a - d), mul_comm (b - d) (a - c)]
  field_simp [sub_ne_zero.mpr hac, sub_ne_zero.mpr hbd,
    sub_ne_zero.mpr had, sub_ne_zero.mpr hbc]
  <;> ring
