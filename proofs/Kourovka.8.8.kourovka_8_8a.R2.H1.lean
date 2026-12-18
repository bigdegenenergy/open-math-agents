import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! A single cyclic subgroup meeting every conjugacy class of a finite
nilpotent group is the whole group. -/

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2.H1 := by
  classical
  intro G _ _ _ a hcover
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨a, ?_⟩
  rcases eq_top_or_exists_le_coatom (Subgroup.zpowers a) with h | ⟨M, hM, haM⟩
  · exact h
  · let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
      (Group.normalizerCondition_of_isNilpotent (G := G)) hM
    have ha : a ∈ M := Subgroup.zpowers_le.mp haM
    have htop : M = ⊤ := by
      apply top_unique
      intro g _
      obtain ⟨n, hn⟩ := hcover g
      obtain ⟨c, hc⟩ := isConj_iff.mp hn.symm
      rw [← hc]
      exact Subgroup.Normal.conj_mem inferInstance _ (M.zpow_mem ha n) c
    exact (hM.ne_top htop).elim
