import OMAReductions.R_mo_401577_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_401577 MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_401577_R1.H1 := by
  intro n Ω u h
  have hd : IsDiscrete (criticalSet Ω u) := by
    apply IsDiscrete.of_nhdsWithin
    intro x hx
    obtain ⟨e, he⟩ := h x hx
    have hleft := he.eventually_left_inverse
    have hxleft := hleft.self_of_nhds
    apply le_pure_iff.mpr
    filter_upwards [hleft.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyc
    have hxy : gradient u y = gradient u x :=
      (show gradient u y = 0 from hyc.2).trans (show gradient u x = 0 from hx.2).symm
    exact Set.mem_singleton_iff.mpr (hy.symm.trans ((congrArg _ hxy).trans hxleft))
  exact dimH_countable (IsLindelof.of_coe.countable_of_isDiscrete hd)
