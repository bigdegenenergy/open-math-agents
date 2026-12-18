import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k _ hk x
  simp only [Algebra.trace_self_apply]
  exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, zero_pow hk.ne']⟩⟩
