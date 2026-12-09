import OMAStatements.S_mo_481600

open OMA.S_mo_481600 MeasureTheory Real

private theorem pairIntegral (c b d : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, ∫ y : ℝ, c * exp (-b*x^2) * exp (-d*y^2)) =
      c * √((π/b)*(π/d)) := by
  simp_rw [integral_const_mul, integral_gaussian]
  rw [integral_mul_const, integral_const_mul, integral_gaussian,
    Real.sqrt_mul (by positivity : 0 ≤ π/b)]
  ring

private theorem center (a : ℝ) : density a (0,0) = 1/(2*π) := by
  simp [density]

private theorem normalized (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, ∫ y : ℝ, density a (x,y)) = 1 := by
  have hf : ∀ x y : ℝ, density a (x,y) =
      (1/(2*π)) * exp (-(a/2)*x^2) * exp (-(a⁻¹/2)*y^2) := by
    intro x y
    unfold density
    simp only [Prod.mk.eta]
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hf]
  rw [pairIntegral _ _ _ (by positivity)]
  have hrad : (π/(a/2))*(π/(a⁻¹/2)) = (2*π)^2 := by
    field_simp
    <;> ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp

private theorem adjForm (h a : ℝ) (hh : 0 < h) (ha : 0 < a) :
    adjoint0 h a = (1/(2*π)) * ((√(inflation h a))⁻¹ - 1) := by
  let b := (1+(h*a/2)^2)/(2*h)
  let d := (1+(h*a⁻¹/2)^2)/(2*h)
  let k := (√(2*π*h))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hk : 0 < √(2*π*h) := by positivity
  have hi : 0 < inflation h a := by unfold inflation; positivity
  have hf : ∀ x y : ℝ, density a (x,y) * kernel0 h a x * kernel0 h a⁻¹ y =
      (1/(2*π)*k^2) * exp (-b*x^2) * exp (-d*y^2) := by
    intro x y
    unfold density kernel0
    dsimp [b,d,k]
    rw [mul_assoc (1/(2*π))]
    calc
      _ = (1/(2*π) * (√(2*π*h))⁻¹ ^ 2) *
          exp (-(a*x^2 + a⁻¹*y^2)/2 + -((1-h*a/2)*x)^2/(2*h) +
            -((1-h*a⁻¹/2)*y)^2/(2*h)) := by
              rw [Real.exp_add, Real.exp_add]
              ring
      _ = _ := by
        rw [mul_assoc (1/(2*π) * (√(2*π*h))⁻¹ ^ 2), ← Real.exp_add]
        congr 1
        congr 1
        field_simp
        <;> ring
  unfold adjoint0
  simp_rw [hf]
  rw [pairIntegral _ _ _ hb, center]
  have hr : (π/b)*(π/d) = (2*π*h)^2 / inflation h a := by
    dsimp [b,d,inflation]
    field_simp
    <;> ring
  rw [hr, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hk2 : k^2 = (2*π*h)⁻¹ := by
    dsimp [k]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [hk2]
  have hs : 0 < √(inflation h a) := by positivity
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_481600.main := by
  intro h hh
  have h1 : 0 < inflation h 1 := by unfold inflation; positivity
  have h2 : 0 < inflation h 2 := by unfold inflation; positivity
  have hlt : inflation h 1 < inflation h 2 := by
    unfold inflation
    norm_num
    ring_nf
    nlinarith [sq_pos_of_pos hh]
  have ha : adjoint0 h 2 < adjoint0 h 1 := by
    rw [adjForm h 2 hh (by norm_num), adjForm h 1 hh (by norm_num)]
    have hinv := (inv_lt_inv₀ (by positivity : 0 < √(inflation h 2))
      (by positivity : 0 < √(inflation h 1))).2 (Real.sqrt_lt_sqrt h1.le hlt)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hinv 1) (by positivity)
  have hc : density 1 (0,0) = density 2 (0,0) := by rw [center, center]
  have hs : score 1 (0,0) = score 2 (0,0) := by simp [score]
  refine ⟨fun a ha => ⟨normalized a ha, adjForm h a hh ha⟩, hc, hs, ha, ?_⟩
  intro E
  rw [← hc, ← hs]
  have hl := neg_abs_le (E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 1)
  have hu := le_abs_self (E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 2)
  have hm1 := le_max_left |E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 1|
    |E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 2|
  have hm2 := le_max_right |E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 1|
    |E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 2|
  linarith
