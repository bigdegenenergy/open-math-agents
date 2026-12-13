import OMAStatements.S_mo_98860

open OMA.S_mo_98860 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  intro n A b hA hb c xStar
  have hc : 0 < c := by
    simpa [c] using hA.inv.dotProduct_mulVec_pos hb
  have hnormal : b ⬝ᵥ xStar = 1 := by
    change b ⬝ᵥ (c⁻¹ • (A⁻¹ *ᵥ b)) = 1
    rw [dotProduct_smul]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'
  have hAxStar : A *ᵥ xStar = c⁻¹ • b := by
    change A *ᵥ (c⁻¹ • (A⁻¹ *ᵥ b)) = c⁻¹ • b
    rw [mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hsym : Aᵀ = A := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hstar : xStar ⬝ᵥ (A *ᵥ xStar) = c⁻¹ := by
    rw [hAxStar, dotProduct_smul, dotProduct_comm xStar b, hnormal, smul_eq_mul, mul_one]
  refine ⟨hc, hnormal, hstar, ?_⟩
  intro x hx
  have hcross : x ⬝ᵥ (A *ᵥ xStar) = c⁻¹ := by
    rw [hAxStar, dotProduct_smul, dotProduct_comm x b, hx, smul_eq_mul, mul_one]
  have hcross' : xStar ⬝ᵥ (A *ᵥ x) = c⁻¹ := by
    rw [← dotProduct_transpose_mulVec A x xStar, hsym, hcross]
  have hdiff : (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) =
      x ⬝ᵥ (A *ᵥ x) - xStar ⬝ᵥ (A *ᵥ xStar) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hcross', hstar]
    ring
  refine ⟨?_, ?_⟩
  · by_cases heq : x = xStar
    · rw [heq]
    · have hpos : 0 < (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) := by
        simpa using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr heq)
      rw [hdiff] at hpos
      exact (sub_pos.mp hpos).le
  · constructor
    · intro heq
      by_contra hne
      have hpos : 0 < (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) := by
        simpa using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      rw [hdiff, heq, sub_self] at hpos
      exact (lt_irrefl 0) hpos
    · rintro rfl
      rfl
