import OMAStatements.S_mo_479330

open OMA.S_mo_479330
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C instC D instD F G adj₁ adj₂ h
  have hadj : adj₁ = adj₂ := Adjunction.ext h
  exact ⟨congrArg (fun adj : F ⊣ G => adj.counit) hadj, hadj⟩
