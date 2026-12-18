import OMAStatements.S_mo_229999

open OMA.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  have hne : A ≠ B := fun e => hB' (e ▸ hA)
  have hnew : B ∉ R.erase A := fun h => hB' (Finset.mem_erase.mp h).2
  refine ⟨insert B (R.erase A), Finset.insert_subset hB ?_, ?_, ?_,
    Finset.mem_insert_self _ _, ?_⟩
  · intro C hC
    exact hR (Finset.mem_erase.mp hC).2
  · rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_of_mem hA]
    have hp := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro h
    rcases Finset.mem_insert.mp h with e | h
    · exact hne e
    · exact (Finset.mem_erase.mp h).1 rfl
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    apply Finset.mem_biUnion.mpr
    by_cases e : C = A
    · subst C
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hC⟩), hxC⟩
