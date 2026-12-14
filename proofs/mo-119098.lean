import OMAStatements.S_mo_119098

open OMA.S_mo_119098

theorem OMA.solution : type_of% @OMA.S_mo_119098.main := by
  constructor
  · intro R S _ _ f hf
    have hu (x : nonZeroDivisors R) : IsUnit (f x) := hf x x.property
    refine ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu, ?_⟩
    intro g hg
    exact IsLocalization.ringHom_ext (nonZeroDivisors R)
      (hg.trans (IsLocalization.lift_comp hu).symm)
  · intro R S _ _ f hf
    let q := algebraMap S (Localization (nonZeroDivisors S))
    have hu (x : nonZeroDivisors R) : IsUnit ((q.comp f) x) :=
      IsLocalization.map_units (Localization (nonZeroDivisors S))
        (⟨f x, hf x x.property⟩ : nonZeroDivisors S)
    refine ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu, ?_⟩
    intro g hg
    exact IsLocalization.ringHom_ext (nonZeroDivisors R)
      (hg.trans (IsLocalization.lift_comp hu).symm)
