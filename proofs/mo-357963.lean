import OMAStatements.S_mo_357963

open OMA.S_mo_357963

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro n hlo hhi
  interval_cases n <;> decide +kernel
