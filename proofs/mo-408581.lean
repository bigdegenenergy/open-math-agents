import OMAStatements.S_mo_408581

open OMA.S_mo_408581

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x hk₁ hk₂ hx
  interval_cases k <;> unfold D
  all_goals
    first
    | rw [Matrix.det_fin_one]
    | rw [Matrix.det_fin_two]
    | rw [Matrix.det_fin_three]
    | change r 7 x = Matrix.det (Matrix.of fun i j : Fin 4 =>
        (Nat.choose (x + 3 + (i : ℕ) + (j : ℕ)) (3 + (j : ℕ)) : ℚ))
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  all_goals interval_cases x <;> decide +kernel
