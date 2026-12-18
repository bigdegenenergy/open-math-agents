import OMAStatements.S_mo_431996

open OMA.S_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs hs1
  apply Finset.sum_le_sum
  intro i hi
  let d := c i * c i
  have hd : 0 ≤ d := mul_nonneg (hc i) (hc i)
  have hda : 0 ≤ d * a i := mul_nonneg hd (ha i)
  have ha1 : a i ≤ 1 := by linarith [hab i, hb i]
  have hb1 : b i ≤ 1 := by linarith [hab i, ha i]
  have hpow : (d * a i) ^ s ≤ d ^ s :=
    Real.rpow_le_rpow hda (mul_le_of_le_one_right hd ha1) hs.le
  have hbpow : b i ≤ b i ^ s := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' (hb i) hb1 hs.le hs1.le)
  have hfactor : (d * a i) ^ s * b i ≤ d ^ s * b i ^ s :=
    mul_le_mul hpow hbpow (hb i) (Real.rpow_nonneg hd s)
  rw [show c i * a i * c i = d * a i by dsimp [d]; ring,
      show c i * b i * c i = d * b i by dsimp [d]; ring,
      Real.rpow_add_of_nonneg hda zero_le_one hs.le, Real.rpow_one,
      Real.mul_rpow hd (hb i), mul_assoc, mul_comm (d * a i)]
  exact mul_le_mul_of_nonneg_right hfactor hda
