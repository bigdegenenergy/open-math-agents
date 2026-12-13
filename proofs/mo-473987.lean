import OMAStatements.S_mo_473987

open OMA.S_mo_473987
open Set

theorem OMA.solution : type_of% @OMA.S_mo_473987.main := by
  constructor
  · intro X _ f hf hp
    have hClosed : IsClosed (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ))) :=
      OnePoint.isClosed_infty.preimage hf
    rw [hClosed.closure_eq] at hp
    refine ⟨OnePoint.isOpen_range_coe.preimage hf, ?_⟩
    rw [← OnePoint.compl_infty, preimage_compl]
    exact interior_eq_empty_iff_dense_compl.mp hp
  · intro X _
    constructor
    · intro h U V hU hV hUV
      letI : ExtremallyDisconnected X := h
      exact ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hUV hU hV
    · intro h
      constructor
      intro U hU
      have hDisjoint : Disjoint U (closure U)ᶜ :=
        Set.disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
      have hClosure := h U (closure U)ᶜ hU isClosed_closure.isOpen_compl hDisjoint
      have hEq : closure ((closure U)ᶜ) = (closure U)ᶜ :=
        Subset.antisymm
          (fun _ hx hy => Set.disjoint_left.mp hClosure hy hx)
          subset_closure
      simpa only [compl_compl] using (closure_eq_iff_isClosed.mp hEq).isOpen_compl
