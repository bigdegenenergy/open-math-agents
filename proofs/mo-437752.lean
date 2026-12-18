import OMAStatements.S_mo_437752

open OMA.S_mo_437752

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_437752.main := by
  decide +kernel
