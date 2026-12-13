import OMAStatements.S_mo_489291

open OMA.S_mo_489291

theorem OMA.solution : type_of% @OMA.S_mo_489291.main := by
  intro α f
  refine ⟨fun x => le_refl (f x), fun _ _ _ hxy hyz => le_trans hxy hyz,
    fun x y => le_total (f x) (f y), InvImage.wf f Ordinal.lt_wf,
    fun _ _ => lt_iff_le_not_ge, ?_⟩
  constructor
  · intro h x y hxy
    exact h x y (le_of_eq hxy) (le_of_eq hxy.symm)
  · intro h x y hxy hyx
    exact h (le_antisymm hxy hyx)
