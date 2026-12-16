import OMAStatements.S_mo_278414

open OMA.S_mo_278414

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  rintro ⟨recover, hRecover⟩
  let r : Roots := ⟨1, 1 / 2, 0, by norm_num, by norm_num⟩
  let s : Roots := ⟨1, 1 / 3, 0, by norm_num, by norm_num⟩
  have admissible (n : ℕ) : (1 : ℂ) ≠ -(n : ℂ) := by
    intro h
    have hr : (1 : ℝ) = -(n : ℝ) := by simpa using congrArg Complex.re h
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hr := hRecover (1 / 2) (1 / 2) 1 r admissible rfl
  have hs := hRecover (1 / 2) (1 / 2) 1 s admissible rfl
  have he := congrArg Roots.e₂ (hr.symm.trans hs)
  norm_num [r, s] at he
