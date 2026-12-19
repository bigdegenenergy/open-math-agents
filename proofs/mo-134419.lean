import OMAStatements.S_mo_134419

open OMA.S_mo_134419

theorem OMA.solution : type_of% @OMA.S_mo_134419.main := by
  intro k₀ k R B _ _ _ _ _ _ τ σ d j A u v ω s t h c hv hc hk hℂ hs y
  have hσ : Function.Injective (σ.mapMatrix A).mulVec := by
    intro x z hxz
    apply hs
    apply smul_right_injective B (pow_ne_zero j hc)
    change c ^ j • (s x * h ^ j) = c ^ j • (s z * h ^ j)
    rw [← hℂ x, ← hℂ z, hxz]
  have hdetσ : (σ.mapMatrix A).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hσ)).ne_zero
  have hdet : A.det ≠ 0 := by
    intro hz
    apply hdetσ
    rw [← σ.map_det, hz, map_zero]
  have hτ : IsUnit (τ.mapMatrix A) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [← τ.map_det]
    exact (isUnit_iff_ne_zero.mpr hdet).map τ
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hτ y
  refine ⟨x, ?_, ?_⟩
  · change u x * ω ^ j = v y
    rw [← hk, hx]
  · intro z hz
    change u z * ω ^ j = v y at hz
    apply Matrix.mulVec_injective_iff_isUnit.mpr hτ
    apply hv
    rw [hk, hx, hz]
