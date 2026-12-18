import OMAStatements.S_mo_49878

open OMA.S_mo_49878

theorem OMA.solution : type_of% @OMA.S_mo_49878.main := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> decide +kernel
  · funext i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
