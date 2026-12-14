import OMAReductions.R_mo_397754_R1

-- Credit: @bigdegenenergy

private lemma integral_equation {α : ℝ}
    (he : OMA.S_mo_397754.Equivalent ((Real.sqrt 5 - 1) / 2) α) :
    ∃ A B C : ℤ, (B : ℝ)^2 - 4 * (A : ℝ) * C = 5 ∧
      (A : ℝ) * α^2 + (B : ℝ) * α + C = 0 := by
  let g : ℝ := (Real.sqrt 5 - 1) / 2
  change OMA.S_mo_397754.Equivalent g α at he
  obtain ⟨a, b, c, d, hdet, hd, he⟩ := he
  have hg : g^2 + g = 1 := by
    dsimp [g]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hdet' : |(a : ℝ) * d - (b : ℝ) * c| = 1 := by exact_mod_cast hdet
  have hdet₂ : ((a : ℝ) * d - (b : ℝ) * c)^2 = 1 := by
    rw [← sq_abs, hdet']
    norm_num
  have hcross := (eq_div_iff hd).mp he
  have hlin : (d : ℝ) * α - b = g * ((a : ℝ) - c * α) := by
    linear_combination hcross
  refine ⟨d^2 - d*c - c^2, d*a + b*c + 2*c*a - 2*d*b, b^2 - b*a - a^2,
    ?_, ?_⟩
  · push_cast
    linear_combination 5 * hdet₂
  · push_cast
    calc
      _ = ((d : ℝ) * α - b)^2 + ((d : ℝ) * α - b) * ((a : ℝ) - c * α) -
          ((a : ℝ) - c * α)^2 := by ring
      _ = (g^2 + g - 1) * ((a : ℝ) - c * α)^2 := by rw [hlin]; ring
      _ = 0 := by rw [hg, sub_self, zero_mul]

theorem OMA.solution : OMA.R_mo_397754_R1.H1 := by
  intro α hα he
  obtain ⟨A, B, C, hD, hroot⟩ := integral_equation he
  let D : ℝ := 2 * (A : ℝ) * α + B
  have hDsq : D^2 = 5 := by
    dsimp [D]
    linear_combination hD + 4 * (A : ℝ) * hroot
  have hDabs : |D| = Real.sqrt 5 := by rw [← hDsq, Real.sqrt_sq_eq_abs]
  have hlo : 2 < |D| := by
    rw [hDabs]
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hhi : |D| < 9 / 4 := by
    rw [hDabs]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h8 : (5 : ℝ) / 2 < Real.sqrt 8 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |(A : ℝ)| + 1)
  apply (Set.finite_lt_nat N).subset
  intro q hq
  obtain ⟨hq, p, hp⟩ := hq
  change q < N
  by_contra hlarge
  let Q : ℝ := q
  let t : ℝ := (p : ℝ) / Q
  have hQ : 0 < Q := by
    change (0 : ℝ) < (q : ℝ)
    exact_mod_cast hq
  have hQ1 : 1 ≤ Q := by
    change (1 : ℝ) ≤ (q : ℝ)
    exact_mod_cast (show 1 ≤ q by omega)
  have hQN : (N : ℝ) ≤ Q := by
    change (N : ℝ) ≤ (q : ℝ)
    exact_mod_cast (le_of_not_gt hlarge)
  have hQA : 2 * |(A : ℝ)| ≤ Q^2 := by
    nlinarith only [hN, hQN, mul_nonneg (sub_nonneg.mpr hQ1) hQ.le]
  change |α - t| < 1 / (Real.sqrt 8 * Q^2) at hp
  have hscaled : |t - α| * Q^2 < 2 / 5 := by
    rw [abs_sub_comm] at hp
    have hpos : 0 < Real.sqrt 8 * Q^2 := by positivity
    have hmul := (lt_div_iff₀ hpos).mp hp
    have hcomp := mul_le_mul_of_nonneg_right h8.le
      (mul_nonneg (abs_nonneg (t - α)) (sq_nonneg Q))
    nlinarith only [hmul, hcomp]
  have hsmall : |(A : ℝ) * (t - α)| ≤ 1 / 5 := by
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_right hQA (abs_nonneg (t - α))
    nlinarith only [hmul, hscaled]
  have hne : (A : ℝ) * (t - α) + D ≠ 0 := by
    intro hz
    have heq : D = -((A : ℝ) * (t - α)) := by linear_combination hz
    rw [heq, abs_neg] at hlo
    linarith only [hlo, hsmall]
  have hupper : |(A : ℝ) * (t - α) + D| ≤ 5 / 2 :=
    (abs_add_le _ _).trans (by linarith only [hhi, hsmall])
  let z : ℤ := A * p^2 + B * p * (q : ℤ) + C * (q : ℤ)^2
  have hz : (z : ℝ) = (t - α) * ((A : ℝ) * (t - α) + D) * Q^2 := by
    have ht : t * Q = (p : ℝ) := div_mul_cancel₀ _ hQ.ne'
    calc
      (z : ℝ) = ((A : ℝ) * t^2 + (B : ℝ) * t + C) * Q^2 := by
        dsimp [z]
        push_cast
        change (A : ℝ) * (p : ℝ)^2 + (B : ℝ) * p * Q + (C : ℝ) * Q^2 = _
        rw [← ht]
        ring
      _ = _ := by
        dsimp [D]
        linear_combination Q^2 * hroot
  have htne : t - α ≠ 0 := by
    apply sub_ne_zero.mpr
    exact Ne.symm (by simpa [t, Q] using hα.ne_rational p (q : ℤ))
  have hzR : (z : ℝ) ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (mul_ne_zero htne hne) (pow_ne_zero _ hQ.ne')
  have hzZ : z ≠ 0 := by exact_mod_cast hzR
  have hzLower : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzZ
  have hzUpper : |(z : ℝ)| < 1 := calc
    |(z : ℝ)| = (|t - α| * Q^2) * |(A : ℝ) * (t - α) + D| := by
      rw [hz, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Q)]
      ring
    _ ≤ (|t - α| * Q^2) * (5 / 2) :=
      mul_le_mul_of_nonneg_left hupper (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ < 1 := by linarith only [hscaled]
  exact (not_lt_of_ge hzLower) hzUpper
