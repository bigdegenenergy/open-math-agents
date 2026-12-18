import OMAStatements.S_mo_352095

open OMA.S_mo_352095

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> constructor <;> decide +kernel
