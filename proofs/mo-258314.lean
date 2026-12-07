import OMAStatements.S_mo_258314

open OMA.S_mo_258314

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258314.main) := by
  intro h
  have h0 := h 2 (0 : PadicComplex 2) isAlgebraic_zero (by simp)
  have hs : (∑' n : ℕ, (0 : PadicComplex 2) ^ (2 ^ n)) = 0 := by
    have : ∀ n : ℕ, (0 : PadicComplex 2) ^ (2 ^ n) = 0 := fun n =>
      zero_pow (pow_ne_zero n two_ne_zero)
    simp only [this, tsum_zero]
  rw [hs] at h0
  exact h0 isAlgebraic_zero
