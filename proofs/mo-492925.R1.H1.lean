import OMAReductions.R_mo_492925_R1

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_492925_R1.H1 := by
  intro n M _ A h
  obtain ⟨D, hDA, hcover, hdisj⟩ := h
  refine ⟨D, hDA, hcover, ?_⟩
  intro e he f hf
  by_cases hEq : e = f
  · subst f
    apply contDiff_id.contDiffOn.congr
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    change e (e.symm x) = x
    exact e.right_inv hx.1
  · have hempty : (e.symm.trans f).source = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact Set.disjoint_left.mp (hdisj he hf hEq) (e.symm.map_source hx.1) hx.2
    rw [hempty]
    exact contDiffOn_empty
