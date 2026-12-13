import OMAStatements.S_mo_446253

open OMA.S_mo_446253

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨?_, ?_, ?_⟩
  · intro g
    refine isometry_iff_dist_eq.mpr fun x y => ?_
    rw [dist_add_right]
    exact (π g).isometry.dist_eq x y
  · constructor
    · rintro ⟨hmul, _⟩ g h
      simpa [add_comm] using hmul g h 0
    · intro hb
      have h₁ : b 1 = b 1 + b 1 := by
        simpa [LinearIsometryEquiv.coe_one] using hb 1 1
      have hz : b 1 = 0 :=
        add_left_cancel (show b 1 + b 1 = b 1 + 0 by simpa using h₁.symm)
      constructor
      · intro g h v
        rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_add, hb]
        ac_rfl
      · intro v
        simp [LinearIsometryEquiv.coe_one, hz]
  · constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, fun g => eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hv g)⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, fun g => by simpa [add_comm] using eq_sub_iff_add_eq.mp (hv g)⟩
