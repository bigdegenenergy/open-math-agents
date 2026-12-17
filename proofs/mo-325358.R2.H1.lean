import OMAReductions.R_mo_325358_R2

-- Credit: @bigdegenenergy for the reduction.
open Pointwise

theorem OMA.solution : OMA.R_mo_325358_R2.H1 := by
  intro G _ k a H B hsub hcover
  have hB : (⋃ s ∈ (Finset.univ : Finset (Fin k)), a s • (B : Set G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ s, a s • (H s : Set G) := by rw [hcover]; exact Set.mem_univ x
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ s, Set.smul_set_mono (hsub s) hs⟩⟩
  have hfin : B.FiniteIndex := Subgroup.finiteIndex_of_leftCoset_cover_const hB
  refine ⟨Nat.pos_of_ne_zero hfin.index_ne_zero, ?_⟩
  simpa using Subgroup.index_le_of_leftCoset_cover_const hB
