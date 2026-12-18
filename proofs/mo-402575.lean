import OMAStatements.S_mo_402575

open OMA.S_mo_402575 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr hlt
  dsimp only
  have hd : 1 - r ^ 2 ≠ 0 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hlt.le)]
  have hp : 0 < 1 + r := by linarith
  have hsum : (∑ i, ∑ j,
      (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2);
          -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      2 / (1 + r) := by
    simp only [Fin.sum_univ_two]
    change (1 / (1 - r ^ 2) + -r / (1 - r ^ 2)) +
      (-r / (1 - r ^ 2) + 1 / (1 - r ^ 2)) = 2 / (1 + r)
    field_simp [hd, hp.ne'] <;> ring
  refine ⟨?_, hsum, ?_⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply] <;> field_simp [hd] <;> ring
  · rw [hsum, div_le_iff₀ hp]
    linarith
