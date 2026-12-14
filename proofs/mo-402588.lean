import OMAStatements.S_mo_402588

open OMA.S_mo_402588

theorem OMA.solution : type_of% @OMA.S_mo_402588.main := by
  intro G A _ _ a ha
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := discreteTopology_bot A
  exact (isCompact_range ha.continuous).finite_of_discrete
