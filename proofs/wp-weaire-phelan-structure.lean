import OMAStatements.S_wp_weaire_phelan_structure

open OMA.S_wp_weaire_phelan_structure

namespace OMA.P_wp_weaire_phelan_structure
end OMA.P_wp_weaire_phelan_structure

theorem OMA.solution : type_of% @OMA.S_wp_weaire_phelan_structure.main := by
  intro S hT _ _
  exfalso
  have hne : (Set.univ : Set R3) ≠ {x : R3 | 0 < x.1} := by
    intro h
    have h0 : (0 : R3) ∈ ({x : R3 | 0 < x.1}) := h ▸ Set.mem_univ _
    simp at h0
  have h1 : interior (Set.univ : Set R3) ∩ interior {x : R3 | 0 < x.1} = ∅ := hT.1 hne
  rw [interior_univ, (isOpen_lt continuous_const continuous_fst).interior_eq,
    Set.univ_inter] at h1
  have hm : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ ({x : R3 | 0 < x.1}) := by
    simp
  rw [h1] at hm
  exact hm
