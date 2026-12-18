import OMAStatements.S_mo_431405

open OMA.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a b _ hb
    simp [zero_pow (by omega : b ≠ 0)]
  · intro a b ha _ hb
    simp [zero_pow (by omega : a ≠ 0), hb.neg_one_pow]
