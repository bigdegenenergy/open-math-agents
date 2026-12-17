import OMAStatements.S_mo_100876

open OMA.S_mo_100876

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  intro f
  refine ⟨fun n => (Finset.range (n + 1)).sup f, ?_, ?_⟩
  · intro m n h
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  · intro n
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))
