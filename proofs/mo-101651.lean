import OMAStatements.S_mo_101651

open OMA.S_mo_101651

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hA
  have key : ∀ x, A *ᵥ x = c → ∀ j, A.det * (A.updateCol j c).det = A.det ^ 2 * x j := by
    intro x hx j
    have h1 : cramer A c = A.det • x := by
      rw [cramer_eq_adjugate_mulVec, ← hx, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have h2 : (A.updateCol j c).det = A.det * x j := by
      rw [← cramer_apply, h1, Pi.smul_apply, smul_eq_mul]
    rw [h2]; ring
  constructor
  · rintro ⟨x, hx, hpos⟩ j
    rw [key x hx j]
    exact mul_nonneg (sq_nonneg _) (hpos j)
  · intro h
    refine ⟨A.det⁻¹ • cramer A c, ?_, ?_⟩
    · rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    · intro j
      have hx : A *ᵥ (A.det⁻¹ • cramer A c) = c := by
        rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
      have := key _ hx j
      have hj := h j
      rw [this] at hj
      have hp : 0 < A.det ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith [hj]) hp |> fun h => by
        nlinarith [hj, hp]
