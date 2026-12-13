import OMAStatements.S_mo_244732

open OMA.S_mo_244732 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_244732.main := by
  intro C _
  constructor
  · intro gaunt
    constructor
    · rintro X Y ⟨e⟩
      exact (gaunt X Y e).choose
    · intro X e
      obtain ⟨h, he⟩ := gaunt X X e
      apply Iso.ext
      exact he.trans (eqToHom_refl X h)
  · rintro ⟨skeletal, trivialAut⟩ X Y e
    have h := skeletal X Y ⟨e⟩
    subst Y
    exact ⟨rfl, congrArg Iso.hom (trivialAut X e)⟩
