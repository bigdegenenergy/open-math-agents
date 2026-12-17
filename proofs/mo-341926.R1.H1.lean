import OMAReductions.R_mo_341926_R1

/-! Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_341926_R1.H1 := by
  intro G hG
  obtain ⟨c⟩ := hG
  have hcount : Fintype.card (Fin 11) * 4 < Fintype.card (Fin 47) := by
    norm_num
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 47 => c v) hcount
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hi)
  refine ⟨s, ⟨?_, hsize⟩⟩
  intro v hv w hw hvw
  have hvi : c v = i := (Finset.mem_filter.mp (hs (Finset.mem_coe.mp hv))).2
  have hwi : c w = i := (Finset.mem_filter.mp (hs (Finset.mem_coe.mp hw))).2
  exact (G.compl_adj v w).2 ⟨hvw, fun hadj => c.valid hadj (hvi.trans hwi.symm)⟩
