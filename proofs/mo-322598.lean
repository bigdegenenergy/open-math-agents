import OMAStatements.S_mo_322598

open OMA.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), ?_⟩
  intro x y
  constructor
  · intro h
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩))).2
  · intro h z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans h⟩
