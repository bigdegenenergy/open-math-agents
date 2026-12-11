import OMAStatements.S_mo_337098

open OMA.S_mo_337098
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C _ D _ W L _ _ hsat X Y h
  obtain ⟨e⟩ := h
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
  refine ⟨φ.Y', φ.f, φ.s, hsat φ.f ?_, φ.hs⟩
  rw [← φ.map_comp_map_s L (Localization.inverts L W), ← hφ]
  infer_instance
