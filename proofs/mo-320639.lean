import OMAStatements.S_mo_320639

open OMA.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h₁ h₂ h₃
    have sign_choice (a : ℝ) (ha : a^2 + y^2 = 1) :
        x₁ = a ∨ a = -x₁ := by
      have hprod : (a - x₁) * (a + x₁) = 0 := by
        nlinarith only [h₁, ha]
      rcases mul_eq_zero.mp hprod with h | h
      · left
        linarith
      · right
        linarith
    rcases sign_choice x₂ h₂ with h | h₂neg
    · exact Or.inl h
    rcases sign_choice x₃ h₃ with h | h₃neg
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h₂neg.trans h₃neg.symm))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
