import OMAStatements.S_mo_303403

open OMA.S_mo_303403

namespace OMA.P_mo_303403

private theorem curvature_radius {k : ℝ} (hk : 0 < k) :
    k * (1 / Real.sqrt k) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt hk.le]
  field_simp [hk.ne']

end OMA.P_mo_303403

open OMA.P_mo_303403

theorem OMA.solution : type_of% @OMA.S_mo_303403.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K r hK R P A
    have hR : K * R ^ 2 = 1 := curvature_radius hK
    calc
      P ^ 2 = 4 * Real.pi ^ 2 * R ^ 2 * (1 - Real.cos (r / R) ^ 2) := by
        dsimp only [P]
        rw [mul_pow, Real.sin_sq]
        ring
      _ = 4 * Real.pi * A - K * A ^ 2 := by
        calc
          _ = 4 * Real.pi * A - (K * R ^ 2) *
              (4 * Real.pi ^ 2 * R ^ 2 * (1 - Real.cos (r / R)) ^ 2) := by
            rw [hR]
            dsimp only [A]
            ring
          _ = _ := by dsimp only [A]; ring
  · intro K r hK R P A
    have hR : -K * R ^ 2 = 1 := curvature_radius (neg_pos.mpr hK)
    calc
      P ^ 2 = 4 * Real.pi ^ 2 * R ^ 2 * (Real.cosh (r / R) ^ 2 - 1) := by
        dsimp only [P]
        rw [mul_pow, Real.sinh_sq]
        ring
      _ = 4 * Real.pi * A - K * A ^ 2 := by
        calc
          _ = 4 * Real.pi * A + (-K * R ^ 2) *
              (4 * Real.pi ^ 2 * R ^ 2 * (Real.cosh (r / R) - 1) ^ 2) := by
            rw [hR]
            dsimp only [A]
            ring
          _ = _ := by dsimp only [A]; ring
  · intro r
    ring
  · intro A K₁ K₂ P₁ P₂ hA hK hP₁ hP₂ e₁ e₂
    have hArea : 0 < A ^ 2 := by positivity
    have hprod := mul_lt_mul_of_pos_right hK hArea
    have hs : P₂ ^ 2 < P₁ ^ 2 := by linarith
    by_contra h
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (add_nonneg hP₂ hP₁)
    nlinarith
