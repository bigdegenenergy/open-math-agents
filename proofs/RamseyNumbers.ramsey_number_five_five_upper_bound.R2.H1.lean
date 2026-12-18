import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The 11-colorable case of the Ramsey bound

A coloring of 46 vertices with 11 colors has a color class of size at least five.
-/

-- Credit: @bigdegenenergy.

private lemma five_in_color_class (G : SimpleGraph (Fin 46)) (h : G.Colorable 11) :
    ¬ (Gᶜ).CliqueFree 5 := by
  classical
  obtain ⟨C⟩ := h
  have hcard : Fintype.card (Fin 11) * 4 < Fintype.card (Fin 46) := by decide
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 46 => C v) hcard
  obtain ⟨s, hs, hs5⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  intro hfree
  apply hfree (t := s)
  refine ⟨?_, hs5⟩
  intro v hv w hw hvw
  have hvc : C v = c := (Finset.mem_filter.mp (hs hv)).2
  have hwc : C w = c := (Finset.mem_filter.mp (hs hw)).2
  exact (G.compl_adj v w).2 ⟨hvw, fun hAdj => C.valid hAdj (hvc.trans hwc.symm)⟩

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2.H1 := by
  intro G h
  rcases h with h | h
  · exact Or.inr (five_in_color_class G h)
  · exact Or.inl (by simpa only [compl_compl] using five_in_color_class (Gᶜ) h)
