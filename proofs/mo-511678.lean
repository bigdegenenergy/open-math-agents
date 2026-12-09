import OMAStatements.S_mo_511678

open OMA.S_mo_511678

theorem OMA.solution : type_of% @OMA.S_mo_511678.main := by
  intro G _
  refine ⟨MulAction.toPermHom G G, ?_⟩
  intro a b h
  have h2 := congrArg (fun p : Equiv.Perm G => p 1) h
  simpa using h2
