import OMAStatements.S_mo_353730

open OMA.S_mo_353730
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 4)).map_eq
  · exact (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 4)).map_eq
  · intro ω
    rw [Matrix.conjTranspose_one, one_mul, mul_one]
    unfold X Eigenvalues
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp [Pi.star_apply, pow_two]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.one_apply]
  · have hSwap : Swap ≠ (1 : Mat) := by
      intro h
      have h₀ := congrArg (fun M : Mat => M 0 0) h
      simpa [Swap, Matrix.one_apply] using h₀
    simp [hSwap]
