import OMAReductions.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R2
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

-- Credit: @bigdegenenergy

private theorem colorable_forces_compl_clique (G : SimpleGraph (Fin 165))
    (h : G.Colorable 32) : ¬ (Gᶜ).CliqueFree 6 := by
  classical
  obtain ⟨c⟩ := h
  have hcard : Fintype.card (Fin 32) * 5 < Fintype.card (Fin 165) := by
    norm_num
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 165 => c v) hcard
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (n := 6) hi
  intro hfree
  apply hfree s
  refine ⟨?_, hsize⟩
  intro x hx y hy hxy
  have hxi := (Finset.mem_filter.mp (hs hx)).2
  have hyi := (Finset.mem_filter.mp (hs hy)).2
  exact (G.compl_adj x y).2 ⟨hxy, fun hadj => c.valid hadj (hxi.trans hyi.symm)⟩

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R2.H1 := by
  intro G hcolor hfree
  rcases hcolor with h | h
  · exact colorable_forces_compl_clique G h hfree.2
  · exact colorable_forces_compl_clique Gᶜ h (by simpa using hfree.1)
