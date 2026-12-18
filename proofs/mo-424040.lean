import OMAStatements.S_mo_424040

open OMA.S_mo_424040

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> decide +kernel
