import OMAStatements.S_mo_407854

open OMA.S_mo_407854

theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  intro G _
  refine ⟨QuotientGroup.mk'_surjective (commutator G), Abelianization.ker_of G, ?_⟩
  intro A _
  exact Abelianization.lift.symm.bijective
