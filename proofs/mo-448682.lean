import OMAStatements.S_mo_448682

open OMA.S_mo_448682

theorem OMA.solution : type_of% @OMA.S_mo_448682.main := by
  intro k M _ _ α _ n
  refine ⟨?_, ?_, ?_⟩
  · intro lengths
    refine ⟨MvPolynomial.aeval (fun i => α (lengths (nodeGenerator i))), ?_, ?_⟩
    · intro i
      exact MvPolynomial.aeval_X _ _
    · intro f hf
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      exact hf i
  · intro lengths f hf
    constructor
    · intro h i
      rw [← hf i, h, origin, MvPolynomial.aeval_X]
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      rw [origin, MvPolynomial.aeval_X]
      exact (hf i).trans (h i)
  · intro hn
    refine ⟨1, MvPolynomial.aeval (fun _ => (1 : k)), ?_, ?_⟩
    · intro i
      simp [MvPolynomial.aeval_X]
    · intro h
      let i : Fin n := ⟨0, hn⟩
      have hi := congrArg (fun f : MvPolynomial (Fin n) k →ₐ[k] k =>
        f (MvPolynomial.X i)) h
      simp [origin, MvPolynomial.aeval_X] at hi
