import OMAStatements.S_mo_104924

open OMA.S_mo_104924

theorem OMA.solution : type_of% @OMA.S_mo_104924.main := by
  rintro ⟨v, E, hv, hE, hI, hEq⟩
  have c0 : ∀ z, z * v z 0 + v z 1 = E z * v z 0 := by
    intro z
    have := congrFun (hEq z) 0
    simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have c1 : ∀ z, v z 0 - z * v z 1 = E z * v z 1 := by
    intro z
    have := congrFun (hEq z) 1
    simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using this
  have ha := ((differentiable_pi.1 hv 0) Complex.I).hasDerivAt
  have hb := ((differentiable_pi.1 hv 1) Complex.I).hasDerivAt
  have he := (hE Complex.I).hasDerivAt
  set a' := deriv (fun z => v z 0) Complex.I
  set b' := deriv (fun z => v z 1) Complex.I
  set e' := deriv E Complex.I
  have k0 : HasDerivAt (fun z => z * v z 0 + v z 1 - E z * v z 0)
      (1 * v Complex.I 0 + Complex.I * a' + b' - (e' * v Complex.I 0 + E Complex.I * a')) Complex.I :=
    (((hasDerivAt_id' Complex.I).mul ha).add hb).sub (he.mul ha)
  have k1 : HasDerivAt (fun z => v z 0 - z * v z 1 - E z * v z 1)
      (a' - (1 * v Complex.I 1 + Complex.I * b') - (e' * v Complex.I 1 + E Complex.I * b')) Complex.I :=
    (ha.sub ((hasDerivAt_id' Complex.I).mul hb)).sub (he.mul hb)
  have z0 : (fun z => z * v z 0 + v z 1 - E z * v z 0) = fun _ => (0:ℂ) := by
    funext z; rw [c0 z]; ring
  have z1 : (fun z => v z 0 - z * v z 1 - E z * v z 1) = fun _ => (0:ℂ) := by
    funext z; rw [c1 z]; ring
  rw [z0] at k0
  rw [z1] at k1
  have d0 := k0.unique (hasDerivAt_const Complex.I (0:ℂ))
  have d1 := k1.unique (hasDerivAt_const Complex.I (0:ℂ))
  have h0 := c0 Complex.I
  have h1 := c1 Complex.I
  set a := v Complex.I 0
  set b := v Complex.I 1
  set e := E Complex.I
  have hI2 := Complex.I_sq
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨ha0, hb0⟩
    apply hI
    funext i
    fin_cases i
    · exact ha0
    · exact hb0
  have hea : e ^ 2 * a = 0 := by
    linear_combination (-(Complex.I + e)) * h0 - h1 + a * hI2
  have heb : e ^ 2 * b = 0 := by
    linear_combination -h0 - (e - Complex.I) * h1 + b * hI2
  have he0 : e = 0 := by
    by_contra hne
    have hp : e ^ 2 ≠ 0 := pow_ne_zero 2 hne
    exact hab ⟨(mul_eq_zero.1 hea).resolve_left hp, (mul_eq_zero.1 heb).resolve_left hp⟩
  rw [he0] at h0 d0 d1
  have ha0 : a = 0 := by
    linear_combination (-Complex.I / 2) * (Complex.I * d0 + d1 + (1 + e') * h0) + (Complex.I * a' / 2) * hI2 + a * hI2
  have hb0 : b = 0 := by
    linear_combination h0 - Complex.I * ha0
  exact hab ⟨ha0, hb0⟩
