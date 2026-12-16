import OMAStatements.S_mo_236172

open OMA.S_mo_236172

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  set K := C 1 with hK
  set a : ℝ := 1 / (K ^ 2 + 2) with ha_def
  have hK2 : 0 < K ^ 2 + 2 := by positivity
  have ha : 0 < a := by positivity
  have haK : a * (K ^ 2 + 2) = 1 := by rw [ha_def]; field_simp
  have ha1 : a < 1 := by nlinarith [sq_nonneg K]
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  set b : ℝ := Real.sqrt (1 - a ^ 2) with hb_def
  have hb : 0 < b := Real.sqrt_pos.mpr h1a
  have hb2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
  have h := hC a b ha hb
  have hd : a ^ 2 + b ^ 2 = 1 := by rw [hb2]; ring
  rw [hd, Real.sqrt_one] at h
  have h1 : Real.sqrt (2 * (a + b)) ^ 2 ≤ (K * Real.sqrt (a * b)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
  have e : K ^ 2 * (a * b) = (1 - 2 * a) * b := by
    have : K ^ 2 * a = 1 - 2 * a := by linarith
    calc K ^ 2 * (a * b) = (K ^ 2 * a) * b := by ring
      _ = (1 - 2 * a) * b := by rw [this]
  nlinarith [mul_pos ha hb]
