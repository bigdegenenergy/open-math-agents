import OMAStatements.S_mo_476597

open OMA.S_mo_476597

theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  refine ⟨fun r i => (r i i).succ, ?_, ?_⟩
  · apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology (f := Nat.succ)).comp
      (continuous_apply_apply i i)
  · intro r i h
    exact Nat.succ_ne_self (r i i) (congrFun h i)
