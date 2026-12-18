import OMAStatements.S_mse_253518

open OMA.S_mse_253518

namespace OMA.P_mse_253518

private theorem quadrant (i : Fin 4) (p : Point) :
    p ∈ rotate i '' lower ↔ p ∈ diamond ∧
      ![0 ≤ p.1 ∧ 0 ≤ p.2, p.1 ≤ 0 ∧ 0 ≤ p.2,
        p.1 ≤ 0 ∧ p.2 ≤ 0, 0 ≤ p.1 ∧ p.2 ≤ 0] i := by
  fin_cases i <;> constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 at h
    change (|a| + |b| ≤ 1) ∧ (0 ≤ a ∧ 0 ≤ b)
    simpa [abs_of_nonneg h.1, abs_of_nonneg h.2.1] using
      And.intro h.2.2 (And.intro h.1 h.2.1)
  · rintro ⟨h, hs⟩
    change |p.1| + |p.2| ≤ 1 at h
    change 0 ≤ p.1 ∧ 0 ≤ p.2 at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg hs.2] at h
    exact ⟨p, ⟨hs.1, hs.2, h⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 at h
    change (|-b| + |a| ≤ 1) ∧ (-b ≤ 0 ∧ 0 ≤ a)
    exact ⟨by rw [abs_neg, abs_of_nonneg h.2.1, abs_of_nonneg h.1]; linarith [h.2.2],
      by linarith [h.2.1], h.1⟩
  · rintro ⟨h, hs⟩
    change |p.1| + |p.2| ≤ 1 at h
    change p.1 ≤ 0 ∧ 0 ≤ p.2 at hs
    rw [abs_of_nonpos hs.1, abs_of_nonneg hs.2] at h
    refine ⟨(p.2, -p.1), ⟨hs.2, by linarith [hs.1], by linarith⟩, ?_⟩
    change (-(-p.1), p.2) = p
    simp
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 at h
    change (|-a| + |-b| ≤ 1) ∧ (-a ≤ 0 ∧ -b ≤ 0)
    exact ⟨by simpa [abs_neg, abs_of_nonneg h.1, abs_of_nonneg h.2.1] using h.2.2,
      by linarith [h.1], by linarith [h.2.1]⟩
  · rintro ⟨h, hs⟩
    change |p.1| + |p.2| ≤ 1 at h
    change p.1 ≤ 0 ∧ p.2 ≤ 0 at hs
    rw [abs_of_nonpos hs.1, abs_of_nonpos hs.2] at h
    refine ⟨(-p.1, -p.2), ⟨by linarith [hs.1], by linarith [hs.2], h⟩, ?_⟩
    change (-(-p.1), -(-p.2)) = p
    simp
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 at h
    change (|b| + |-a| ≤ 1) ∧ (0 ≤ b ∧ -a ≤ 0)
    exact ⟨by rw [abs_neg, abs_of_nonneg h.2.1, abs_of_nonneg h.1]; linarith [h.2.2],
      h.2.1, by linarith [h.1]⟩
  · rintro ⟨h, hs⟩
    change |p.1| + |p.2| ≤ 1 at h
    change 0 ≤ p.1 ∧ p.2 ≤ 0 at hs
    rw [abs_of_nonneg hs.1, abs_of_nonpos hs.2] at h
    refine ⟨(-p.2, p.1), ⟨by linarith [hs.2], hs.1, by linarith⟩, ?_⟩
    change (p.1, -(-p.2)) = p
    simp

end OMA.P_mse_253518

open OMA.P_mse_253518

theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    change (p ∈ lower ∨ p ∈ upper) ↔ p ∈ square
    simp only [lower, upper, square, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
      · exact ⟨hx, by linarith, hy, by linarith⟩
      · exact ⟨by linarith, hx, by linarith, hy⟩
    · rintro ⟨hx, hx', hy, hy'⟩
      rcases le_total (p.1 + p.2) 1 with h | h
      · exact Or.inl ⟨hx, hy, h⟩
      · exact Or.inr ⟨hx', hy', h⟩
  · ext p
    constructor
    · intro h
      change p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ p.1 + p.2 at h
      obtain ⟨hx, hy, h⟩ := h
      refine ⟨halfTurn p, ?_, ?_⟩
      · change 0 ≤ 1 - p.1 ∧ 0 ≤ 1 - p.2 ∧ (1 - p.1) + (1 - p.2) ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [halfTurn]
    · rintro ⟨q, h, rfl⟩
      change 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 at h
      obtain ⟨hx, hy, h⟩ := h
      change 1 - q.1 ≤ 1 ∧ 1 - q.2 ≤ 1 ∧ 1 ≤ (1 - q.1) + (1 - q.2)
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro p
    constructor
    · intro h
      rcases le_total 0 p.1 with hx | hx <;> rcases le_total 0 p.2 with hy | hy
      · exact ⟨0, (quadrant 0 p).2 ⟨h, hx, hy⟩⟩
      · exact ⟨3, (quadrant 3 p).2 ⟨h, hx, hy⟩⟩
      · exact ⟨1, (quadrant 1 p).2 ⟨h, hx, hy⟩⟩
      · exact ⟨2, (quadrant 2 p).2 ⟨h, hx, hy⟩⟩
    · rintro ⟨i, hi⟩
      exact ((quadrant i p).1 hi).1
  · intro p i j hx hy hi hj
    have hi' := ((quadrant i p).1 hi).2
    have hj' := ((quadrant j p).1 hj).2
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | obtain ⟨hix, hiy⟩ := hi'
        obtain ⟨hjx, hjy⟩ := hj'
        exfalso
        first
        | exact hx (le_antisymm hix hjx)
        | exact hx (le_antisymm hjx hix)
        | exact hy (le_antisymm hiy hjy)
        | exact hy (le_antisymm hjy hiy)
