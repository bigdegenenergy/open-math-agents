import OMAStatements.S_mo_168841

open OMA.S_mo_168841

theorem OMA.solution : type_of% @OMA.S_mo_168841.main := by
  intro H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨compl_sup_distrib a b, compl_compl_inf_distrib a b, compl_compl_compl a⟩
  · simp only [compl_bot, compl_top, and_self]
  · intro a b ha hb
    refine ⟨?_, compl_compl_compl a, ?_, ?_, ?_, ?_, ?_, inf_compl_self a⟩
    · rw [compl_compl_inf_distrib, ha, hb]
    · exact compl_compl_compl ((a ⊔ b)ᶜ)
    · exact le_sup_left.trans le_compl_compl
    · exact le_sup_right.trans le_compl_compl
    · intro c hc hac hbc
      rw [regSup, ← hc]
      exact compl_le_compl (compl_le_compl (sup_le hac hbc))
    · rw [regSup, compl_sup_distrib, ha, compl_inf_self, compl_bot]
  · intro a b c ha _ _
    rw [regSup, regSup, ← inf_sup_left, compl_compl_inf_distrib, ha]
