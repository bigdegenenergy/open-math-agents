import OMAStatements.S_mo_43774

open OMA.S_mo_43774

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_43774.main := by
  decide +kernel
