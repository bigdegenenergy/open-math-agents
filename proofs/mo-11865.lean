import OMAStatements.S_mo_11865

open OMA.S_mo_11865

theorem OMA.solution : type_of% @OMA.S_mo_11865.main := by
  intro α _ mu
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  infer_instance
