import OMAStatements.S_mo_162046

open OMA.S_mo_162046

namespace OMA.P_mo_162046

lemma firstX (x y : ℝ) : ux x y = (4 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := by
  unfold ux aronsson
  rw [deriv_sub_const, Real.deriv_rpow_const]
  congr 2
  norm_num

lemma firstY (x y : ℝ) : uy x y = -(4 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by
  unfold uy aronsson
  rw [deriv_const_sub, Real.deriv_rpow_const, neg_mul]
  congr 2
  norm_num

lemma second (c z : ℝ) (hz : 0 < z) :
    deriv (fun t : ℝ => c * t ^ (1 / 3 : ℝ)) z =
      c * ((1 / 3 : ℝ) * z ^ (-2 / 3 : ℝ)) := by
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hz.ne')).const_mul c
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num] at h
  exact h.deriv

lemma powers (z : ℝ) (hz : 0 < z) :
    (z ^ (1 / 3 : ℝ)) ^ 2 * z ^ (-2 / 3 : ℝ) = 1 := by
  rw [pow_two, ← Real.rpow_add hz, ← Real.rpow_add hz]
  rw [show (1 / 3 : ℝ) + 1 / 3 + (-2 / 3) = 0 by norm_num, Real.rpow_zero]

end OMA.P_mo_162046

open OMA.P_mo_162046

theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  simp only [uxx, uxy, uyy, firstX, firstY, deriv_const, second _ _ hx, second _ _ hy]
  have product (c z : ℝ) (hz : 0 < z) :
      (c * z ^ (1 / 3 : ℝ)) ^ 2 * (c * ((1 / 3 : ℝ) * z ^ (-2 / 3 : ℝ))) =
        c ^ 3 * (1 / 3 : ℝ) := by
    calc
      _ = c ^ 3 * (1 / 3 : ℝ) * ((z ^ (1 / 3 : ℝ)) ^ 2 * z ^ (-2 / 3 : ℝ)) := by ring
      _ = _ := by rw [powers z hz, mul_one]
  rw [product _ _ hx, product _ _ hy]
  ring
