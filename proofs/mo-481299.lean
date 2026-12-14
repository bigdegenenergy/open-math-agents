import OMAStatements.S_mo_481299

open OMA.S_mo_481299

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  classical
  intro α r s
  constructor
  · intro hs ⟨X, hsX, hdesc⟩
    have excluded (y : α) (hy : Acc r y) : y ∉ X := by
      induction hy with
      | intro y _ ih =>
        intro hyX
        obtain ⟨z, hzX, hzy⟩ := hdesc y hyX
        exact ih z hzy hzX
    exact excluded s hs hsX
  · intro h
    refine Classical.byContradiction (fun hs => ?_)
    apply h
    refine ⟨{y | ¬ Acc r y}, hs, ?_⟩
    intro y hy
    change ¬ Acc r y at hy
    change ∃ z, ¬ Acc r z ∧ r z y
    refine Classical.byContradiction (fun hn => ?_)
    apply hy
    refine Acc.intro y (fun z hzy => ?_)
    refine Classical.byContradiction (fun hz => ?_)
    exact hn ⟨z, hz, hzy⟩
