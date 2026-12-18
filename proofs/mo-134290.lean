import OMAStatements.S_mo_134290

open OMA.S_mo_134290

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 89 by norm_num)
  have haq : a ^ 2 - (9 / 2) * a - 1 / 2 = 0 := by
    rw [ha]
    linear_combination hs / 16
  have h9 : 9 < Real.sqrt 89 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h10 : Real.sqrt 89 < 10 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have ha0 : a ≤ 0 := by linarith
  have ha1 : -(1 / 4) ≤ a := by linarith
  have hf (x : ℝ) : p x = 1 + (x - 1) * (x - 2) * (1 / 2 + a * (x - 3)) := by
    rw [hp]
    ring
  have h1 : p 1 = 1 := by rw [hf]; ring
  have h2 : p 2 = 1 := by rw [hf]; ring
  have h3 : p 3 = 2 := by rw [hf]; ring
  have hd (x : ℝ) :
      deriv p x = a * (3 * x ^ 2) + (1 / 2 - 6 * a) * (2 * x) + (11 * a - 3 / 2) := by
    rw [show p = _ from funext hp]
    have h := (((((hasDerivAt_pow 3 x).const_mul a).add
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 - 6 * a))).add
      ((hasDerivAt_id' (x := x)).const_mul (11 * a - 3 / 2))).add_const 2).sub_const (6 * a)
    convert h.deriv using 1 <;> norm_num
  have d1 : deriv p 1 = 2 * a - 1 / 2 := by rw [hd]; ring
  have d2 : deriv p 2 = 1 / 2 - a := by rw [hd]; ring
  have d3 : deriv p 3 = 3 / 2 + 2 * a := by rw [hd]; ring
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [h2, h1, h3, show (3 : ℝ) - 1 = 2 by norm_num, h2]
    norm_num
  · rw [h2, h1, show (3 : ℝ) - 1 = 2 by norm_num, d3, d2, d1]
    linear_combination -haq
  · intro x hx
    rw [hf]
    have hc : 0 ≤ 1 / 2 + a * (x - 3) := by
      linarith [mul_nonneg_of_nonpos_of_nonpos ha0 (sub_nonpos.mpr hx)]
    by_cases hlow : x ≤ 1
    · have hh := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlow)
        (show x - 2 ≤ 0 by linarith)
      linarith [mul_nonneg hh hc]
    by_cases hhigh : 2 ≤ x
    · have hh := mul_nonneg (show 0 ≤ x - 1 by linarith) (sub_nonneg.mpr hhigh)
      linarith [mul_nonneg hh hc]
    have hd0 : (x - 1) * (x - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hc1 : 1 / 2 + a * (x - 3) ≤ 1 := by
      have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) (sub_nonpos.mpr hx)
      nlinarith only [hh, show 1 ≤ x by linarith]
    have hb := mul_nonneg_of_nonpos_of_nonpos hd0 (sub_nonpos.mpr hc1)
    nlinarith only [hb, sq_nonneg (x - 3 / 2)]
