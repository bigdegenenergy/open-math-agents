import OMAStatements.S_mo_359135

open OMA.S_mo_359135

theorem OMA.solution : type_of% @OMA.S_mo_359135.main := by
  intro H _ _ A z hA hz
  let B (v : H) := A v - z • v
  have hzpos : 0 < |z.im| := abs_pos.mpr hz
  have hinner (v : H) :
      inner ℂ v (B v) = inner ℂ v (A v) - z * (↑(‖v‖ ^ 2) : ℂ) := by
    simp only [B, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow] <;> rfl
  have him (v : H) : (inner ℂ v (B v)).im = -(z.im * ‖v‖ ^ 2) := by
    rw [hinner, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      (hA v).1]
    ring
  have hre (v : H) :
      (inner ℂ v (B v)).re = (inner ℂ v (A v)).re - z.re * ‖v‖ ^ 2 := by
    rw [hinner, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcoerc (v : H) : |z.im| * ‖v‖ ≤ ‖B v‖ := by
    by_cases hv : v = 0
    · simp [hv, B]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h := (Complex.abs_im_le_norm (inner ℂ v (B v))).trans
      (norm_inner_le_norm v (B v))
    rw [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)] at h
    apply (mul_le_mul_iff_right₀ hvpos).mp
    calc
      ‖v‖ * (|z.im| * ‖v‖) = |z.im| * ‖v‖ ^ 2 := by ring
      _ ≤ ‖v‖ * ‖B v‖ := h
  have hdiv (v : H) : ‖v‖ ≤ ‖B v‖ / |z.im| :=
    (le_div_iff₀' hzpos).mpr (hcoerc v)
  refine ⟨hcoerc, ?_, ?_⟩
  · intro v
    change (inner ℂ v (A v)).re ≤
      (1 / |z.im| + |z.re| / |z.im| ^ 2) * ‖B v‖ ^ 2
    have hreal := (le_abs_self (inner ℂ v (B v)).re).trans
      ((Complex.abs_re_le_norm (inner ℂ v (B v))).trans
        (norm_inner_le_norm v (B v)))
    have hspec := mul_le_mul_of_nonneg_right (le_abs_self z.re) (sq_nonneg ‖v‖)
    calc
      (inner ℂ v (A v)).re ≤ ‖v‖ * ‖B v‖ + |z.re| * ‖v‖ ^ 2 := by
        rw [hre] at hreal
        linarith
      _ ≤ (‖B v‖ / |z.im|) * ‖B v‖ + |z.re| * (‖B v‖ / |z.im|) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (hdiv v) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdiv v) 2)
            (abs_nonneg _))
      _ = _ := by
        rw [div_pow]
        simp only [div_eq_mul_inv, one_mul]
        ring
  · intro v w heq
    change B v = B w at heq
    have hzero : B (v - w) = 0 := calc
      B (v - w) = B v - B w := by
        simp only [B, map_sub, smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr heq
    have h := hdiv (v - w)
    rw [hzero, norm_zero, zero_div] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
