import OMAStatements.S_mo_333425

open OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    change p.1 + ((1 : ℝ) : AngleCircle) = p.1
    rw [AddCircle.coe_period, add_zero]
  · intro p t ht h
    have h₁ : p.1 + (t : AngleCircle) = p.1 := congrArg Prod.fst h
    have h₂ : p.2 + ((Real.sqrt 2 * t : ℝ) : AngleCircle) = p.2 := congrArg Prod.snd h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (add_eq_left.mp h₁)
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (add_eq_left.mp h₂)
    simp only [zsmul_eq_mul, mul_one] at hn hm
    exact irrational_sqrt_two.ne_rational m n
      ((eq_div_iff (hn ▸ ht.ne')).mpr (by rw [hn]; exact hm.symm))
