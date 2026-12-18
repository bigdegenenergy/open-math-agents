import OMAStatements.S_mo_245556

open OMA.S_mo_245556

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_245556.main := by
  decide +kernel
