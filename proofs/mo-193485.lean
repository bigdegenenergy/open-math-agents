import OMAStatements.S_mo_193485

open OMA.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · rintro c r hr ⟨h₀, h₁⟩
    have hc := (abs_lt.mp h₀).1
    have hrc := (abs_lt.mp h₁).2
    linarith
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
