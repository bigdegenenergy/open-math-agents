import OMAStatements.S_mo_199109

open OMA.S_mo_199109

theorem OMA.solution : type_of% @OMA.S_mo_199109.main := by
  intro N x
  refine ⟨Matrix.det_vandermonde x, sq_nonneg _, ?_, ?_⟩
  · rw [sq_pos_iff, Matrix.det_vandermonde_ne_zero_iff]
  · intro σ
    have h : |(Matrix.vandermonde (x ∘ σ)).det| = |(Matrix.vandermonde x).det| :=
      Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl (Fin N)) (Matrix.vandermonde x)
    calc
      (Matrix.vandermonde (x ∘ σ)).det ^ 2 = |(Matrix.vandermonde (x ∘ σ)).det| ^ 2 := (sq_abs _).symm
      _ = |(Matrix.vandermonde x).det| ^ 2 := congrArg (fun a : ℝ => a ^ 2) h
      _ = (Matrix.vandermonde x).det ^ 2 := sq_abs _
