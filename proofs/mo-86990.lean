import OMAStatements.S_mo_86990

open OMA.S_mo_86990

theorem OMA.solution : type_of% @OMA.S_mo_86990.main := by
  refine ⟨fun K _ _ _ => ?_, fun K _ _ _ => ?_⟩
  · exact IsCyclotomicExtension.Rat.three_pid K
  · exact IsCyclotomicExtension.Rat.five_pid K
