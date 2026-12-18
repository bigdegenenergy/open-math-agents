import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h1 := h (Real.pi / 2)
    have s1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have c1 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    have s2 : Real.sin (2 * (Real.pi / 2)) = 0 := by rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.sin_pi
    have c2 : Real.cos (2 * (Real.pi / 2)) = -1 := by rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.cos_pi
    rw [s1, c1, s2, c2] at h1
    have hab : a * b = 0 := by linear_combination -1 * h1
    exact mul_eq_zero.mp hab
  · rintro (rfl | rfl) x <;> ring
