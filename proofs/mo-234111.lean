import OMAStatements.S_mo_234111

open OMA.S_mo_234111

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_234111.main := by
  refine ⟨rfl, rfl, ?_⟩
  intro m hm
  interval_cases m <;> norm_num [a, row]
