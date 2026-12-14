import OMAStatements.S_mo_212951

open OMA.S_mo_212951

theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  refine ⟨fun P => ?_⟩
  letI := P
  have f : (1 : Fin 2) ⟶ 0 := 0
  exact absurd (CategoryTheory.leOfHom f) (by decide)
