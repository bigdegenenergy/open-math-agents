import OMAStatements.S_mo_452394

open CategoryTheory OMA.S_mo_452394

theorem OMA.solution : type_of% @OMA.S_mo_452394.main := by
  intro J K C _ _ _ _ i
  letI : ∀ F : J ⥤ C, i.HasRightKanExtension F := fun F => by
    letI : i.HasPointwiseRightKanExtension F := fun X => by
      change Limits.HasLimit (StructuredArrow.proj X i ⋙ F)
      infer_instance
    infer_instance
  exact ⟨i.ran, ⟨i.ranAdjunction C⟩⟩
