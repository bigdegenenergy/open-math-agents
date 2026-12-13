import OMAStatements.S_mo_486074

open OMA.S_mo_486074
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  constructor
  · intro s t h
    cases s with
    | @mk b hb =>
      cases t with
      | @mk c hc =>
        change b = c at h
        subst c
        rfl
  · intro b
    constructor
    · rintro ⟨s, rfl⟩
      exact @SymmetricCategory.symmetry C _ _ s
    · intro h
      exact ⟨{ toBraidedCategory := b, symmetry := h }, rfl⟩
