import OMAStatements.S_mo_420184

open OMA.S_mo_420184

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_420184.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
