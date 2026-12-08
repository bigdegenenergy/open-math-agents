import OMAStatements.S_mo_468519

open OMA.S_mo_468519
open Set Matroid

theorem OMA.solution : type_of% @OMA.S_mo_468519.main := by
  classical
  intro α M e hn hc
  have hco : M.Coindep {e} := by
    rw [coindep_iff_compl_spanning (singleton_subset_iff.mpr hn.mem_ground)]
    exact not_not.mp (fun h => hc (isColoop_iff_sdiff_not_spanning.mpr h))
  constructor
  · intro B
    by_cases heB : e ∈ B
    · have hU : B \ {e} ∪ {e} = B :=
        sdiff_union_of_subset (singleton_subset_iff.mpr heB)
      simp [heB, hn.indep.contract_isBase_iff, hU, disjoint_sdiff_left]
    · rw [hco.delete_isBase_iff]
      simp [heB, disjoint_singleton_right]
  · intro C
    constructor
    · intro hC
      by_cases heC : e ∈ C
      · right
        have hs : ({e} : Set α) ⊂ C := by
          refine ssubset_of_ne_of_subset ?_ (singleton_subset_iff.mpr heC)
          intro h
          exact hC.not_indep (h ▸ hn.indep)
        exact ⟨heC, hC.contract_isCircuit hs,
          deleteElem_indep_iff.mpr ⟨hC.sdiff_singleton_indep heC, by simp⟩⟩
      · exact Or.inl ⟨heC, delete_isCircuit_iff.mpr
          ⟨hC, disjoint_singleton_right.mpr heC⟩⟩
    · rintro (⟨_, hC⟩ | ⟨heC, hC, hi⟩)
      · exact hC.of_delete
      · obtain ⟨D, hD, hCD, hDC⟩ := hC.exists_subset_isCircuit_of_contract
        have heD : e ∈ D := by
          by_contra h
          apply hD.not_indep
          exact hi.of_delete.subset (subset_sdiff.mpr ⟨
            hDC.trans (by rw [sdiff_union_of_subset (singleton_subset_iff.mpr heC)]),
            disjoint_singleton_right.mpr h⟩)
        have hU : C \ {e} ∪ {e} = C :=
          sdiff_union_of_subset (singleton_subset_iff.mpr heC)
        have hCD' : C ⊆ D := by
          rw [← hU]
          exact union_subset hCD (singleton_subset_iff.mpr heD)
        rw [hU] at hDC
        rwa [Subset.antisymm hDC hCD'] at hD
