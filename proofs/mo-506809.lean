import OMAStatements.S_mo_506809

open OMA.S_mo_506809

theorem OMA.solution : type_of% @OMA.S_mo_506809.main := by
  intro R _ _ _ _ A B C hAB hBC hex
  obtain ⟨E, hproj, hbimod, hstar, hnorm⟩ := hex
  refine ⟨E.comp (StarSubalgebra.inclusion hBC).toAlgHom.toLinearMap, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    exact hproj a
  · intro a₁ a₂ b
    exact hbimod a₁ a₂ (StarSubalgebra.inclusion hBC b)
  · intro b
    exact hstar (StarSubalgebra.inclusion hBC b)
  · intro b
    exact hnorm (StarSubalgebra.inclusion hBC b)
