import OMAStatements.S_mo_228220

open OMA.S_mo_228220

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_228220.main := by
  intro n hn
  have hn' : n < 5 := Finset.mem_range.mp hn
  interval_cases n <;> decide +kernel
