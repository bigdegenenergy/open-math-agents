import OMAStatements.S_mo_314219

open OMA.S_mo_314219

theorem OMA.solution : type_of% @OMA.S_mo_314219.main := by
  intro m hm n hn
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
  have hnhi := Finset.mem_range.mp hn
  interval_cases m <;> interval_cases n <;> decide +kernel
