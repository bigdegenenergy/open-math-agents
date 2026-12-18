import OMAStatements.S_mo_333764

open OMA.S_mo_333764 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨X, -X, 1, by simp, ?_⟩
    change (X : ℤ[X]) ^ 3 + (-X) ^ 3 + 1 ^ 3 = 1
    ring
  · refine ⟨C (-6) * X ^ 2, 1 + 6 * X ^ 3, 1 - 6 * X ^ 3, ?_, ?_⟩
    · rw [natDegree_C_mul_X_pow 2 (-6 : ℤ) (by norm_num)]
      decide
    · change (C (-6) * X ^ 2 : ℤ[X]) ^ 3 +
        (1 + 6 * X ^ 3) ^ 3 + (1 - 6 * X ^ 3) ^ 3 = 2
      rw [map_neg, map_ofNat]
      ring
