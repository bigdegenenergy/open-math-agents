import OMAStatements.S_mo_414796

open OMA.S_mo_414796

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  refine ⟨by norm_num, ?_⟩
  have lower : (45126 : ℕ) ^ 14628 < 6436343 ^ 10000 := by decide +kernel
  have upper : (6436343 : ℕ) ^ 10000 < 45126 ^ 14629 := by decide +kernel
  have lowerReal : (45126 : ℝ) ^ 14628 < (6436343 : ℝ) ^ 10000 := by
    exact_mod_cast lower
  have upperReal : (6436343 : ℝ) ^ 10000 < (45126 : ℝ) ^ 14629 := by
    exact_mod_cast upper
  have lowerLog := Real.log_lt_log (by positivity) lowerReal
  have upperLog := Real.log_lt_log (by positivity) upperReal
  simp only [Real.log_pow, Nat.cast_ofNat] at lowerLog upperLog
  have denominator : 0 < Real.log (45126 : ℝ) := Real.log_pos (by norm_num)
  rw [show (23 : ℝ) ^ 5 = 6436343 by norm_num,
    show (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 by norm_num]
  constructor
  · apply (lt_div_iff₀ denominator).2
    linarith only [lowerLog]
  · apply (div_lt_iff₀ denominator).2
    linarith only [upperLog]
