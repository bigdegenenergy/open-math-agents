import OMAStatements.S_mse_4157573

open OMA.S_mse_4157573

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have residues : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have square : Int.ModEq 4 (m ^ 2) 1 := by
    rcases residues with h | h
    · have h₁ : Int.ModEq 4 m 1 := h
      exact h₁.pow 2
    · have h₃ : Int.ModEq 4 m 3 := h
      exact h₃.pow 2
  have base : Int.ModEq 4 p 1 := hp
  have difference := square.sub (base.pow k)
  have hzero : (m ^ 2 - p ^ k) % 4 = 0 := by
    simpa [Int.ModEq] using difference
  exact ⟨hzero, by omega⟩
