import OMAStatements.S_mo_225699

open OMA.S_mo_225699

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp hp7
  constructor
  · norm_num
  · refine ⟨by omega, ?_⟩
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hhalf : (p - 3) / 2 * 2 = p - 3 := by omega
    have hsplit : p = (p - 3) + 3 := by omega
    have hpowers : (2 : ℤ) ^ p = 2 ^ (p - 3) * 2 ^ 3 :=
      (congrArg (fun n : ℕ => (2 : ℤ) ^ n) hsplit).trans (pow_add _ _ _)
    rw [mul_pow, ← pow_mul, hhalf, hpowers, one_pow]
    ring
