import OMAStatements.S_mo_116544

open OMA.S_mo_116544

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ hzero hone hfun hmul
  have hexists (x : ℕ) : φ x (2 ^ x) := by
    induction x with
    | zero => exact hzero
    | succ x ih =>
      rw [Nat.pow_succ]
      exact hmul x 1 (2 ^ x) 2 ih hone
  have hgraph (x y : ℕ) : φ x y ↔ y = 2 ^ x := by
    constructor
    · exact fun h => hfun x y (2 ^ x) h (hexists x)
    · rintro rfl
      exact hexists x
  refine ⟨hgraph, ?_⟩
  intro x₁ x₂ y₁ y₂ hle h₁ h₂
  rw [(hgraph x₁ y₁).mp h₁, (hgraph x₂ y₂).mp h₂]
  exact Nat.pow_le_pow_right (by decide) hle
