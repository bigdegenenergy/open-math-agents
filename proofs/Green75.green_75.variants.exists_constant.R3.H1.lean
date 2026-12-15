import OMAReductions.R_Green75_green_75_variants_exists_constant_R3

-- Credit: @bigdegenenergy

open scoped Finset

/-- Reflection in the center pairs the points strictly on opposite sides of the
line through a noncentral point and its reflection. -/
theorem OMA.solution : OMA.R_Green75_green_75_variants_exists_constant_R3.H1 := by
  classical
  unfold OMA.R_Green75_green_75_variants_exists_constant_R3.H1
  intro X hX hsym
  obtain ⟨c, hc⟩ := hsym
  let r (x : ℝ × ℝ) : ℝ × ℝ := (2 * c.1 - x.1, 2 * c.2 - x.2)
  have hr (x : ℝ × ℝ) (hx : x ∈ X) : r x ∈ X := hc x hx
  have hinv (x : ℝ × ℝ) : r (r x) = x := by
    apply Prod.ext <;> dsimp [r] <;> ring
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < #X from hX)
  have hex : ∃ p ∈ X, p ≠ c := by
    by_cases hac : a = c
    · exact ⟨b, hb, fun hbc => hab (hac.trans hbc.symm)⟩
    · exact ⟨a, ha, hac⟩
  obtain ⟨p, hp, hpc⟩ := hex
  have hpq : p ≠ r p := by
    intro h
    apply hpc
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      change p.1 = 2 * c.1 - p.1 at h₁
      linarith
    · have h₂ := congrArg Prod.snd h
      change p.2 = 2 * c.2 - p.2 at h₂
      linarith
  have hcross (x : ℝ × ℝ) :
      Green75.cross p (r p) (r x) = -Green75.cross p (r p) x := by
    dsimp [Green75.cross, r]
    ring
  have hcounts : Green75.leftCount X p (r p) = Green75.rightCount X p (r p) := by
    unfold Green75.leftCount Green75.rightCount
    apply Finset.card_bij' (fun x _ => r x) (fun x _ => r x)
    · intro x hx
      obtain ⟨hxX, hxpos⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr x hxX, by rw [hcross]; linarith⟩
    · intro x hx
      obtain ⟨hxX, hxneg⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr x hxX, by rw [hcross]; linarith⟩
    · intro x _
      exact hinv x
    · intro x _
      exact hinv x
  exact ⟨p, hp, r p, hr p hp, hpq, by simp [Green75.imbalance, hcounts]⟩
