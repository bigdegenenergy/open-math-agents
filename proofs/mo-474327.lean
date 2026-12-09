import OMAStatements.S_mo_474327

open OMA.S_mo_474327

theorem OMA.solution : type_of% @OMA.S_mo_474327.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simp only [LucasLehmer.s]
  norm_num
