import OMAStatements.S_mo_363595

open OMA.S_mo_363595

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  constructor
  · intro h n
    refine ⟨LinearMap.range_le_ker_iff.mp (h n).ge, ?_⟩
    apply Submodule.Quotient.subsingleton_iff.mpr
    rw [← h n, Submodule.comap_subtype_self]
  · intro h n
    refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (h n).1)
    intro x hx
    have htop := Submodule.Quotient.subsingleton_iff.mp (h n).2
    change (⟨x, hx⟩ : LinearMap.ker (d (n + 1))) ∈
      (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype
    rw [htop]
    exact Submodule.mem_top
