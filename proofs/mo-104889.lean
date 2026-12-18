import OMAStatements.S_mo_104889

theorem OMA.solution : type_of% @OMA.S_mo_104889.main := by
  intro n
  simp only [OMA.S_mo_104889.Q]
  constructor <;> ring
