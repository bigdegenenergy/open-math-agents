import OMAStatements.S_mo_300516

open OMA.S_mo_300516

theorem OMA.solution : type_of% @OMA.S_mo_300516.main := by
  intro V _ _ α addα smulα involution antiunitary
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c v₁ v₂ w
    constructor
    · rw [addα, inner_add_left]
    · rw [smulα, inner_smul_left, starRingEnd_apply, star_star]
  · intro c v w₁ w₂
    exact ⟨inner_add_right _ _ _, inner_smul_right _ _ _⟩
  · intro v w
    simpa only [involution] using antiunitary v (α w)
  · intro v h
    have hv : α v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (h (α v))
    have hzero : α (0 : V) = 0 := by
      simpa using smulα 0 v
    calc
      v = α (α v) := (involution v).symm
      _ = 0 := by rw [hv, hzero]
  · intro V₁ V₂ _ _ _ _ p
    apply Prod.ext
    · change Complex.I • (Complex.I • p.1) = -p.1
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    · change -(Complex.I • -(Complex.I • p.2)) = -p.2
      rw [smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
