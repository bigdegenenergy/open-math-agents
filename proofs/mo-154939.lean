import OMAStatements.S_mo_154939

open OMA.S_mo_154939 Equiv.Perm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h₁ h₂ heq
    have hs := congrArg (fun p : Equiv.Perm (Fin (2 * k)) => sign p) heq
    change sign (c₁ * c₂) = sign σ at hs
    rw [map_mul, sign_of_cycleType' c₁, sign_of_cycleType' c₂,
      sign_of_cycleType' σ, h₁, h₂, hσ] at hs
    have he : Even (2 * k) := ⟨k, two_mul k⟩
    have ht : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [he.neg_one_pow, ht.neg_one_pow, hk.neg_one_pow] at hs
  · decide +kernel
