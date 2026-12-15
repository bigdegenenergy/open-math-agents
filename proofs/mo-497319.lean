import OMAStatements.S_mo_497319

open OMA.S_mo_497319
open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  intro a
  by_cases ha : ℵ₀ ≤ a
  · simp [ha, Cardinal.add_eq_self ha, Cardinal.power_self_eq ha]
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (lt_of_not_ge ha)
    simp only [ha, or_false]
    constructor
    · constructor
      · intro h
        have hn : n + n = n := by exact_mod_cast h
        have hz : n = 0 := by omega
        simp [hz]
      · rintro h
        simp [h]
    · constructor
      · intro h
        by_cases hn : n = 0
        · exact Or.inl (by simp [hn])
        · change ((↑(2 : ℕ) : Cardinal) ^ (↑n : Cardinal)) =
            (↑n : Cardinal) ^ (↑n : Cardinal) at h
          rw [Cardinal.power_natCast, Cardinal.power_natCast, ← Nat.cast_pow,
            ← Nat.cast_pow] at h
          have hp : (2 : ℕ) ^ n = n ^ n := by exact_mod_cast h
          have he : 2 = n := Nat.pow_left_injective hn hp
          exact Or.inr (by simp [← he])
      · rintro (h | h) <;> simp [h, Cardinal.power_zero]
