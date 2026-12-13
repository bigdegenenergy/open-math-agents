import OMAStatements.S_mo_307916

open OMA.S_mo_307916
open Set

theorem OMA.solution : type_of% @OMA.S_mo_307916.main := by
  intro X Y _ _ _ D hD f hf hnc
  rw [preimage_iUnion]
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  rw [isNowhereDense_iff_disjoint, Set.disjoint_left]
  intro x hx hxInterior
  letI : DiscreteTopology (D n) := hD n
  let a : D n := ⟨f x, hx⟩
  have ha : IsOpen ({a} : Set (D n)) := isOpen_discrete _
  obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp ha
  have haV : f x ∈ V := by
    change a ∈ (Subtype.val : D n → X) ⁻¹' V
    rw [hEq]
    exact mem_singleton a
  let U := interior (closure (f ⁻¹' D n)) ∩ f ⁻¹' V
  have hU : IsOpen U := isOpen_interior.inter (hV.preimage hf)
  have hxU : x ∈ U := ⟨hxInterior, haV⟩
  have hclosed : IsClosed (f ⁻¹' ({f x} : Set X)) := isClosed_singleton.preimage hf
  have hconstant : ∀ y ∈ U, f y = f x := by
    intro y hy
    by_contra hne
    have hyDiff : y ∈ U \ f ⁻¹' ({f x} : Set X) := ⟨hy, hne⟩
    obtain ⟨z, hzDiff, hzD⟩ :=
      mem_closure_iff.mp (interior_subset hy.1) _ (hU.sdiff hclosed) hyDiff
    have hzV : (⟨f z, hzD⟩ : D n) ∈ (Subtype.val : D n → X) ⁻¹' V := hzDiff.1.2
    rw [hEq] at hzV
    exact hzDiff.2 (congrArg Subtype.val (mem_singleton_iff.mp hzV))
  obtain ⟨y, hy, z, hz, hyz⟩ := hnc U hU ⟨x, hxU⟩
  exact hyz ((hconstant y hy).trans (hconstant z hz).symm)
