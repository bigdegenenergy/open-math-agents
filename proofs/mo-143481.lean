import OMAStatements.S_mo_143481

open OMA.S_mo_143481

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  have hInd : IsHereditary InductiveReals := by
    constructor
    · intro S hS
      exact hS.1
    · intro x hx S hS
      exact hS.2 x (hx S hS)
  refine ⟨hInd, fun S hS _ hx => hx S hS, ?_⟩
  intro r
  constructor
  · intro hr
    let S : Set ℝ := {x | ∃ n : ℕ, (n : ℝ) = x}
    have hS : IsHereditary S := by
      constructor
      · exact ⟨0, Nat.cast_zero⟩
      · intro x hx
        obtain ⟨n, hn⟩ := hx
        exact ⟨n + 1, by rw [Nat.cast_succ, hn]⟩
    exact hr S hS
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => simpa only [Nat.cast_zero] using hInd.1
    | succ n ih => simpa only [Nat.cast_succ] using hInd.2 (n : ℝ) ih
