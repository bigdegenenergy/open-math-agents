import OMAStatements.S_mo_346123

open OMA.S_mo_346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  let q : ℤ := p
  let d : ℤ := Int.gcd x q
  let a := q / d
  let b := x / d
  let s := Int.gcdA x q
  let t := Int.gcdB x q
  have hdq : d ∣ q := Int.gcd_dvd_right x q
  have haq : a * d = q := Int.ediv_mul_cancel hdq
  have hbx : b * d = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x q)
  have hq : q ≠ 0 := by
    change (p : ℤ) ≠ 0
    exact_mod_cast hp.ne_zero
  have hd : d ≠ 0 := by
    intro hz
    apply hq
    simpa [hz] using haq.symm
  have hbez : d = x * s + q * t := Int.gcd_eq_gcd_ab x q
  have hunit : t * a - s * (-b) = 1 := by
    apply mul_left_cancel₀ hd
    calc
      d * (t * a - s * (-b)) = (b * d) * s + (a * d) * t := by ring
      _ = d * 1 := by rw [hbx, haq, ← hbez, mul_one]
  have htop : t * q + s * x = d := by rw [hbez]; ring
  have hbottom : (-b) * q + a * x = 0 := by
    rw [← haq, ← hbx]
    ring
  have hclear : d * (-(s * a)) + s * q = 0 := by
    rw [← haq]
    ring
  have hquot : a * q = q ^ 2 / d := by
    rw [pow_two, Int.mul_ediv_assoc q hdq]
    exact mul_comm a q
  refine ⟨!![t, s; -b, a], !![1, -(s * a); 0, 1], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, hunit]
    exact isUnit_one
  · simp [Matrix.det_fin_two_of]
  · change !![t, s; -b, a] * !![q, 0; x, q] * !![1, -(s * a); 0, 1] =
      Matrix.diagonal ![d, q ^ 2 / d]
    simp only [Matrix.mul_fin_two, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      htop, hbottom, hclear, hquot]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
