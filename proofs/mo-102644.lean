import OMAStatements.S_mo_102644

open OMA.S_mo_102644

namespace OMA.P_mo_102644

lemma eq_of_diff {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (k : ℤ) (h : a - b = 2 * (k : ℝ)) : a = b := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
  have hhi : (k : ℝ) < 1 := by linarith
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhi' : k < 1 := by exact_mod_cast hhi
  have hk : k = 0 := by omega
  subst k
  push_cast at h
  linarith

lemma eq_of_sum {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (k : ℤ) (h : a + b = 2 * (k : ℝ)) : a = b := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  have hlo : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hhi : (k : ℝ) ≤ 1 := by linarith
  have hlo' : (0 : ℤ) ≤ k := by exact_mod_cast hlo
  have hhi' : k ≤ 1 := by exact_mod_cast hhi
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> push_cast at h <;> linarith

lemma orbit_unique {x a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hxa : orbit x a) (hxb : orbit x b) : a = b := by
  obtain ⟨j, hj | hj⟩ := hxa <;> obtain ⟨k, hk | hk⟩ := hxb
  · apply eq_of_diff ha hb (k - j)
    push_cast
    linarith
  · apply eq_of_sum ha hb (k - j)
    push_cast
    linarith
  · apply eq_of_sum ha hb (j - k)
    push_cast
    linarith
  · apply eq_of_diff ha hb (j - k)
    push_cast
    linarith

end OMA.P_mo_102644

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [reflectZero]
  · intro x
    unfold reflectOne
    ring
  · intro x
    unfold reflectOne reflectZero
    ring
  · intro x
    let k : ℤ := ⌊x / 2⌋
    let r : ℝ := x - 2 * (k : ℝ)
    have hlow : (k : ℝ) ≤ x / 2 := Int.floor_le _
    have hhigh : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith
    have hr₂ : r < 2 := by dsimp [r]; linarith
    have hex : ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ orbit x y := by
      by_cases hr₁ : r ≤ 1
      · refine ⟨r, ⟨hr₀, hr₁⟩, k, Or.inl ?_⟩
        dsimp [r]
        ring
      · refine ⟨2 - r, ⟨by linarith, by linarith⟩, k + 1, Or.inr ?_⟩
        push_cast
        dsimp [r]
        ring
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, hy, fun z hz => OMA.P_mo_102644.orbit_unique hz.1 hy.1 hz.2 hy.2⟩
