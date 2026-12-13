import OMAStatements.S_mo_412755

open OMA.S_mo_412755

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  intro G X _ _
  refine ⟨MulAction.mem_orbit_self, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, MulAction.mem_orbit_self x⟩
  · intro x y
    by_cases h : Disjoint (MulAction.orbit G x) (MulAction.orbit G y)
    · exact Or.inr h
    · obtain ⟨z, hx, hy⟩ := Set.not_disjoint_iff.mp h
      exact Or.inl ((MulAction.orbit_eq_iff.mpr hx).symm.trans
        (MulAction.orbit_eq_iff.mpr hy))
