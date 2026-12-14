import OMAStatements.S_mo_199789

open OMA.S_mo_199789

theorem OMA.solution : type_of% @OMA.S_mo_199789.main := by
  intro n hn
  have hne : firstPontryagin n ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) h
    have hc : (n : ℝ) = 0 := by
      simpa [firstPontryagin, map_sum, map_pow, MvPolynomial.eval_X] using he
    exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) (Nat.cast_eq_zero.mp hc)
  have hz : MvPolynomial.eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 := by
    simp [firstPontryagin, map_sum, map_pow, MvPolynomial.eval_X]
  have hi : isHyperoctahedralInvariant n (firstPontryagin n) := by
    constructor
    · intro σ
      simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.rename_X]
      exact Equiv.sum_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2)
    · intro ε hε
      simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.aeval_X, mul_pow,
        ← MvPolynomial.C_pow, hε, MvPolynomial.C_1, one_mul]
  refine ⟨hne, hz, hi, ?_⟩
  intro S hS hinj
  apply hne
  apply hinj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (hS _ hi hz))
