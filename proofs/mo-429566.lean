import OMAStatements.S_mo_429566

open OMA.S_mo_429566

theorem OMA.solution : type_of% @OMA.S_mo_429566.main := by
  intro m h g q₁ q₂ v₁ v₂ hm hh p₁ p₂ hp₁ hp₂ δ a b J
  have hδ : δ = max 0 ((p₂ - p₁) / 2) := rfl
  have ha : a = p₁ + δ := rfl
  have hb : b = p₂ - δ := rfl
  have hJ : J = m * δ / h := rfl
  have hd : 0 ≤ δ := by rw [hδ]; exact le_max_left _ _
  have hnon : 0 ≤ J := by rw [hJ]; positivity
  have hbal : h * J = m * δ := by rw [hJ]; field_simp
  have hcases : (δ = 0 ∧ p₂ ≤ p₁) ∨ (δ = (p₂ - p₁) / 2 ∧ p₁ ≤ p₂) := by
    by_cases hp : p₂ ≤ p₁
    · left
      exact ⟨hδ.trans (max_eq_left (by linarith)), hp⟩
    · right
      exact ⟨hδ.trans (max_eq_right (by linarith)), le_of_lt (lt_of_not_ge hp)⟩
  have hgap : b ≤ a := by
    rcases hcases with ⟨hd', hp⟩ | ⟨hd', hp⟩ <;> linarith
  have hzero : δ = 0 ∨ a = b := by
    rcases hcases with ⟨hd', hp⟩ | ⟨hd', hp⟩
    · exact Or.inl hd'
    · exact Or.inr (by linarith)
  have hcomp : J = 0 ∨ a = b := by
    rcases hzero with hd' | hab
    · left
      rw [hJ, hd']
      simp
    · exact Or.inr hab
  change -(Real.pi / 2) < p₁ ∧ p₁ < Real.pi / 2 at hp₁
  change -(Real.pi / 2) < p₂ ∧ p₂ < Real.pi / 2 at hp₂
  have hac : a ∈ angleChart := by
    change -(Real.pi / 2) < a ∧ a < Real.pi / 2
    rcases hcases with ⟨hd', hp⟩ | ⟨hd', hp⟩ <;> constructor <;> linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  have hbc : b ∈ angleChart := by
    change -(Real.pi / 2) < b ∧ b < Real.pi / 2
    rcases hcases with ⟨hd', hp⟩ | ⟨hd', hp⟩ <;> constructor <;> linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  refine ⟨?_, ?_, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change m * (a - p₁) = h * J ∧ m * (b - p₂) = -(h * J) ∧ b ≤ a ∧ 0 ≤ J ∧ J * (a - b) = 0
    refine ⟨?_, ?_, hgap, hnon, ?_⟩
    · rw [ha, hbal]; ring
    · rw [hb, hbal]; ring
    · rcases hcomp with hj | hab
      · simp [hj]
      · simp [hab]
  · rintro ⟨x,y,K⟩ hs
    change m * (x - p₁) = h * K ∧ m * (y - p₂) = -(h * K) ∧ y ≤ x ∧ 0 ≤ K ∧ K * (x-y) = 0 at hs
    rcases hs with ⟨hx, hy, hxy, hk, hc⟩
    let d := h * K / m
    have hd0 : 0 ≤ d := by dsimp [d]; positivity
    have hdm : m * d = h * K := by dsimp [d]; field_simp
    have hx' : x = p₁ + d := by
      apply (mul_left_cancel₀ (ne_of_gt hm))
      rw [mul_add, hdm]
      linarith [show m * (x - p₁) = m*x - m*p₁ by ring]
    have hy' : y = p₂ - d := by
      apply (mul_left_cancel₀ (ne_of_gt hm))
      rw [mul_sub, hdm]
      linarith [show m * (y - p₂) = m*y - m*p₂ by ring]
    have he : d = δ := by
      rw [hδ]
      rcases mul_eq_zero.mp hc with hK | hxy'
      · have hd' : d = 0 := by simp [d, hK]
        rw [hd', max_eq_left (by linarith)]
      · have hd' : d = (p₂ - p₁)/2 := by linarith
        rw [max_eq_right (by linarith)]
        exact hd'
    have hK : K = J := by
      apply (mul_left_cancel₀ (ne_of_gt hh))
      rw [← hdm, he, hbal]
    exact Prod.ext (by linarith) (Prod.ext (by linarith) hK)
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (le_of_lt hbc.1) (le_of_lt hac.2) hgap
  · rcases hcomp with hj | hab
    · simp [hj]
    · simp [hab]
  · rw [ha, hJ]
    dsimp [p₁, freePredictor, approachVelocity]
    field_simp
    ring
  · rw [hb, hJ]
    dsimp [p₂, freePredictor, approachVelocity]
    field_simp
    ring
  · intro q
    have hdq := ((Real.hasDerivAt_cos q).const_mul (m*g)).neg
    change HasDerivAt (fun θ : ℝ => -(m*g*Real.cos θ)) (-(m*g * -Real.sin q)) q at hdq
    simpa only [mul_neg, neg_neg] using hdq
  · exact Real.sin_sq_add_cos_sq a
  · exact Real.sin_sq_add_cos_sq b
  · intro u w huw
    unfold kineticDistance
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hterm : 0 ≤ δ * (u-w-(a-b)) := by
      rcases hzero with hd' | hab
      · simp [hd']
      · apply mul_nonneg hd
        linarith
    have he : (u-p₁)^2 + (w-p₂)^2 - ((a-p₁)^2 + (b-p₂)^2) =
        (u-a)^2 + (w-b)^2 + 2 * (δ * (u-w-(a-b))) := by
      rw [ha, hb]
      ring
    linarith [sq_nonneg (u-a), sq_nonneg (w-b)]
