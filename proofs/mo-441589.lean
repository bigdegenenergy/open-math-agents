import OMAStatements.S_mo_441589

open OMA.S_mo_441589

theorem OMA.solution : type_of% @OMA.S_mo_441589.main := by
  intro μ i j hc
  have hArm : armLen μ.transpose (j, i) = legLen μ (i, j) := by
    simp [armLen, legLen]
  have hLeg : legLen μ.transpose (j, i) = armLen μ (i, j) := by
    simp [armLen, legLen]
  refine ⟨hArm, hLeg, ?_, ?_, ?_⟩
  · simp [hookLen, hArm, hLeg, Nat.add_comm (legLen μ (i, j))]
  · unfold hookLen
    omega
  have hInter : μ.row i ∩ μ.col j = {(i, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, YoungDiagram.mem_row_iff, YoungDiagram.mem_col_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, by rintro ⟨rfl, rfl⟩; exact ⟨⟨hc, rfl⟩, ⟨hc, rfl⟩⟩⟩
  have hCard := Finset.card_union_add_card_inter (μ.row i) (μ.col j)
  rw [hInter, Finset.card_singleton, ← μ.rowLen_eq_card, ← μ.colLen_eq_card] at hCard
  have hBound : (μ.row i ∪ μ.col j).card ≤ μ.card := by
    apply Finset.card_le_card
    intro c hcUnion
    rw [YoungDiagram.mem_cells]
    rcases Finset.mem_union.mp hcUnion with hRow | hCol
    · exact (YoungDiagram.mem_row_iff.mp hRow).1
    · exact (YoungDiagram.mem_col_iff.mp hCol).1
  have hRowLen := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hColLen := YoungDiagram.mem_iff_lt_colLen.mp hc
  simp only [hookLen, armLen, legLen, Prod.fst, Prod.snd]
  omega
