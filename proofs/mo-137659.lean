import OMAStatements.S_mo_137659

open OMA.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  change (x ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 = 0 ↔
    (x, y) ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Set (ℝ × ℝ))
  have roots (a : ℝ) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
    simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg (a := a) (b := (1 : ℝ)))
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg (x ^ 2 - 1)) (sq_nonneg (y ^ 2 - 1))]
  simp only [sq_eq_zero_iff, sub_eq_zero, roots, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  tauto
