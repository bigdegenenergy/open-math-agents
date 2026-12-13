import OMAStatements.S_mo_446988

open OMA.S_mo_446988

theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  intro G _ _ _ P
  have translate (x : G) :
      (fun y => P + y) '' connectedComponent x = connectedComponent (P + x) := by
    exact (Homeomorph.addLeft P).isQuotientMap.image_connectedComponent
      (by simp [isConnected_singleton]) x
  have atZero : (fun y => P + y) '' connectedComponent (0 : G) =
      connectedComponent P := by
    simpa only [add_zero] using translate 0
  have fixesZero : ((fun y => P + y) '' connectedComponent (0 : G) =
      connectedComponent 0) ↔ P ∈ connectedComponent 0 := by
    rw [atZero, connectedComponent_eq_iff_mem]
  refine ⟨atZero, fixesZero, ⟨fun h => fixesZero.mp (h 0), ?_⟩⟩
  intro h x
  have hPx : P + x ∈ connectedComponent x := by
    apply (continuous_add_const x).image_connectedComponent_subset (0 : G) |>.trans
      (by rw [zero_add])
    exact ⟨P, h, rfl⟩
  exact (translate x).trans (connectedComponent_eq hPx).symm
