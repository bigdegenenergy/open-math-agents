import OMAStatements.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_contra h
    push_neg at h
    nlinarith only [h.1, h.2, hx, hy]
  · intro m hm h
    rcases h with h | h <;> norm_num at h <;> linarith
