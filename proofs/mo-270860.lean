import OMAStatements.S_mo_270860

open OMA.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  dsimp only
  constructor
  · intro h
    have hz : Complex.I * (a : ℂ) = 0 := congrFun h (0 : Fin 2)
    exact (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)) hz
  · funext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases i
    · change 0 * (Complex.I * (a : ℂ)) + (Complex.I * (a : ℂ)) * lam =
        lam * (Complex.I * (a : ℂ))
      rw [zero_mul, zero_add, mul_comm]
    · change (Complex.I * (b : ℂ)) * (Complex.I * (a : ℂ)) + 0 * lam = lam * lam
      calc
        _ = (Complex.I * Complex.I) * ((a : ℂ) * (b : ℂ)) := by ring
        _ = -(a : ℂ) * (b : ℂ) := by rw [Complex.I_mul_I, neg_one_mul, neg_mul]
        _ = _ := by rw [← hlam, pow_two]
