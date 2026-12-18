import OMAStatements.S_mo_311595

open OMA.S_mo_311595

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have ht : Real.sqrt 3 ≤ 2 := by nlinarith
  have hp : 0 < Real.sqrt 3 + 2 := by linarith
  have hd : 0 < 2 * (Real.sqrt 3 + 2) := by positivity
  let d : ℝ := -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))
  have hd0 : 0 ≤ d := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hd1 : d ≤ 1 / 2 := by
    dsimp [d]
    rw [← neg_div, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htr : A.trace = -1 := by norm_num [A, Matrix.trace_fin_two_of]
  have hdet : A.det = 1 / 4 := by
    rw [A, Matrix.det_fin_two_of]
    nlinarith [hs]
  refine ⟨htr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, htr, hdet, map_neg, map_one]
    have hc : Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 2 : ℝ) ^ 2 := by
      rw [← map_pow]
      norm_num
    have hhalf : 2 * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [two_mul, ← map_add]
      norm_num
    rw [hc]
    linear_combination -Polynomial.X * hhalf
  · have he : X = Matrix.diagonal ![(1 / 2 : ℝ), d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X, d, Matrix.diagonal]
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · exact hd0
  · have he : -(A * X + X * A.transpose) = Matrix.diagonal ![(1 : ℝ), 0] := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [A, X, Matrix.diagonal]
      all_goals field_simp [ne_of_gt hp] <;> ring
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · have he : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X =
        Matrix.diagonal ![(0 : ℝ), 1 / 2 - d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X, d, Matrix.diagonal, Matrix.one_apply]
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · exact sub_nonneg.mpr hd1
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, A, X]
