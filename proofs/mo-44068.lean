import OMAStatements.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
  change (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
    ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0
  have hs : M ^ 2 = M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨by simp [M], by rw [hs]; norm_num [M, Matrix.one_apply], ?_⟩
  intro n _
  rw [pow_add M n 2, hs, mul_add, mul_one, pow_succ]
  rfl
