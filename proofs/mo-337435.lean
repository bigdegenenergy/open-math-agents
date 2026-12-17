import OMAStatements.S_mo_337435

open OMA.S_mo_337435

theorem OMA.solution : type_of% @OMA.S_mo_337435.main := by
  intro f x hx
  apply f.one_of_mem_closedBall
  simpa only [mem_closedBall_iff_norm, sub_zero, Real.norm_eq_abs] using hx
