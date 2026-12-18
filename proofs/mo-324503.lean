import OMAStatements.S_mo_324503

open OMA.S_mo_324503

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n hlo hhi
  interval_cases n <;> decide_cbv
