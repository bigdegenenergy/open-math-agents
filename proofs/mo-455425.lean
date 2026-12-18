import OMAStatements.S_mo_455425

open OMA.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · constructor
    · intro x y h
      dsimp at h
      linarith
    · intro y
      exact ⟨y - 1, sub_add_cancel y 1⟩
  · have h101 : Odd (101 : ℕ) := by decide
    have h3 : Odd (3 : ℕ) := by decide
    constructor
    · apply StrictMono.injective
      intro x y hxy
      have hp := h101.strictMono_pow hxy
      have hq := h3.strictMono_pow hxy
      dsimp at hp hq ⊢
      linarith
    · intro y
      let f : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
      let b : ℝ := |y - 17| + 1
      have hb : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg (y - 17)]
      have hb0 : 0 ≤ b := by linarith
      have hc : b ≤ b ^ 3 := by
        simpa using (pow_le_pow_right₀ hb (show 1 ≤ (3 : ℕ) by decide))
      have hp : 0 ≤ b ^ 101 := pow_nonneg hb0 _
      have hy : y ∈ Set.Icc (f (-b)) (f b) := by
        constructor
        · change (-b) ^ 101 + (-b) ^ 3 + 17 ≤ y
          rw [h101.neg_pow, h3.neg_pow]
          dsimp [b] at hc
          linarith [neg_abs_le (y - 17)]
        · change y ≤ b ^ 101 + b ^ 3 + 17
          dsimp [b] at hc
          linarith [le_abs_self (y - 17)]
      have hf : Continuous f := by dsimp [f]; fun_prop
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -b ≤ b by linarith) hf.continuousOn hy
      exact ⟨x, hx⟩
