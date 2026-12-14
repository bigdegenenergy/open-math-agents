import OMAStatements.S_mo_163318

open OMA.S_mo_163318

theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  intro G _ _ separates simple
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, normal, finite, avoids⟩ := separates g hg
  rcases normal.eq_bot_or_eq_top with hN | hN
  · subst N
    haveI := finite
    haveI : Finite G :=
      Finite.of_injective _ (QuotientGroup.quotientBot (G := G)).symm.injective
    exact not_finite G
  · exact avoids (hN ▸ Subgroup.mem_top g)
