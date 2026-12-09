import OMAStatements.S_mo_55423

open OMA.S_mo_55423

theorem OMA.solution : type_of% @OMA.S_mo_55423.main := by
  classical
  intro E hE hr
  by_contra! h
  have ht : AddCommGroup.torsion E.toAffine.Point = ⊤ :=
    top_unique fun P _ => h P
  haveI : Subsingleton (E.toAffine.Point ⧸ AddCommGroup.torsion E.toAffine.Point) := by
    rw [ht]
    exact QuotientAddGroup.subsingleton_quotient_top
  simp [mwRank] at hr
