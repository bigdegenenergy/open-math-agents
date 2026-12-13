import OMAStatements.S_mo_353500

open OMA.S_mo_353500

theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α equiv peiffer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rfl
  · intro x y
    simp [tgt, equiv, mul_assoc]
  · intro g₁ g₂
    apply SemidirectProduct.ext <;> simp [idMor]
  · intro g
    simp [src, tgt, idMor]
  · intro a b c
    apply SemidirectProduct.ext <;> simp [vcomp, mul_assoc]
  · intro a
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · apply SemidirectProduct.ext <;> simp [vcomp, idMor]
    · apply SemidirectProduct.ext <;> simp [vcomp, idMor, src]
    · simp [tgt, vinv, src]
    · apply SemidirectProduct.ext <;> simp [vcomp, vinv, idMor, src]
    · apply SemidirectProduct.ext <;> simp [vcomp, vinv, idMor, tgt]
  · intro a₁ a₂ b₁ b₂ ha _
    change a₂.right = τ a₁.left * a₁.right at ha
    apply SemidirectProduct.ext
    · simp only [vcomp, SemidirectProduct.mul_left]
      rw [ha]
      simp only [map_mul, MulAut.mul_apply, peiffer, mul_assoc, inv_mul_cancel_left]
    · rfl
