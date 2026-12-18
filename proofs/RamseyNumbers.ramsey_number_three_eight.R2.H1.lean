import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R2.H1 := by
  classical
  intro G hColor
  obtain ⟨c⟩ := hColor
  have hPigeon : Fintype.card (Fin 3) * 9 < Fintype.card (Fin 28) := by
    norm_num
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 28 => c v) hPigeon
  have hLarge : 8 ≤ (Finset.univ.filter (fun v : Fin 28 => c v = i)).card := by
    omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hLarge
  have hClique : (Gᶜ).IsNClique 8 s := by
    refine ⟨?_, hcard⟩
    intro v hv w hw hvw
    apply (G.compl_adj v w).2
    refine ⟨hvw, fun hadj => c.valid hadj ?_⟩
    exact ((Finset.mem_filter.mp (hs hv)).2).trans
      ((Finset.mem_filter.mp (hs hw)).2).symm
  exact hClique.not_cliqueFree
