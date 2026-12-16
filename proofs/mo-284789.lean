import OMAStatements.S_mo_284789

open OMA.S_mo_284789

namespace OMA.P_mo_284789

lemma rectangle_homeomorphic : Nonempty (Rectangle 2 2 ≃ₜ Rectangle 2 4) := by
  let stretch := affineHomeomorph (2 : ℝ) 0 (by norm_num)
  have himage :
      stretch '' Set.Icc (0 : ℝ) (↑(2 : ℕ)) = Set.Icc (0 : ℝ) (↑(4 : ℕ)) := by
    dsimp only [stretch]
    rw [affineHomeomorph_image_Icc _ _ _ _ (by norm_num)]
    norm_num
  exact ⟨Homeomorph.prodCongr (Homeomorph.refl _)
    ((stretch.image _).trans (Homeomorph.setCongr himage))⟩

lemma count_square : dimerCount 2 2 = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma count_rectangle : dimerCount 2 4 = 5 := by
  decide +kernel

end OMA.P_mo_284789

theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 1, 2, by decide, by decide, by decide, by decide,
    OMA.P_mo_284789.rectangle_homeomorphic, ?_⟩
  change dimerCount 2 2 ≠ dimerCount 2 4
  rw [OMA.P_mo_284789.count_square, OMA.P_mo_284789.count_rectangle]
  decide
