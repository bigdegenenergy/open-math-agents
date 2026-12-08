import OMAStatements.S_mo_284929

open OMA.S_mo_284929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284929.main) := by
  intro h
  have hn := h 4 (by decide)
  norm_num at hn
