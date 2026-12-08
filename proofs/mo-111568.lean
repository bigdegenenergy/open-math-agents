import OMAStatements.S_mo_111568

open OMA.S_mo_111568

theorem OMA.solution : type_of% @OMA.S_mo_111568.main := by
  intro N inst T hT
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm (Configuration N))) (codeEntropy T)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  exact ⟨m, fun c => hmin c (Finset.mem_univ c)⟩
