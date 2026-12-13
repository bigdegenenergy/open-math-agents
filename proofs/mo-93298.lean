import OMAStatements.S_mo_93298

open OMA.S_mo_93298

theorem OMA.solution : type_of% @OMA.S_mo_93298.main := by
  intro X F s t h
  apply TopCat.Presheaf.section_ext F ⊤ s t
  intro x hx
  exact congrFun h x
