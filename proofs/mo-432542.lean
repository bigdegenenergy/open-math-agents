import OMAStatements.S_mo_432542

open OMA.S_mo_432542
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  intro C _ I h
  obtain ⟨hI⟩ := h
  refine ⟨Limits.IsInitial.ofUniqueHom (fun P => ⟨hI.to P.X, ?_⟩) ?_⟩
  · change 𝟙 I ≫ hI.to P.X ≫ P.p = hI.to P.X
    rw [Category.id_comp, hI.to_comp]
  · intro P f
    exact Idempotents.Karoubi.hom_ext _ _ (hI.hom_ext _ _)
