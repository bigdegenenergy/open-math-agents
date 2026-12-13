import OMAStatements.S_mo_459064

open OMA.S_mo_459064

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  have hY : Complex.I + Complex.I ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    norm_num [Complex.add_im] at him
  have hsum : (1 : ℂ) + (Complex.I + Complex.I) ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    norm_num [Complex.add_im] at him
  have heq := h 1 (Complex.I + Complex.I) one_ne_zero hY hsum (by
    norm_num [Complex.norm_mul_sin_arg, Complex.add_im])
  norm_num [Complex.tan_arg, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
    Complex.add_re, Complex.add_im] at heq
