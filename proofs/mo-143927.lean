import OMAStatements.S_mo_143927

open OMA.S_mo_143927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro h
  let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 ^ 2
  have hp : ∃ Q : Fin 1 → Fin 1 → ℤ,
      p = ∑ i : Fin 1, ∑ j : Fin 1,
        MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j := by
    refine ⟨fun _ _ => 1, ?_⟩
    simp [p, pow_two]
  obtain ⟨a, ha⟩ := h 1 (by decide) p hp
  have he := congrArg (fun q : MvPolynomial (Fin 1) ℤ =>
    MvPolynomial.eval (fun _ => 1) q) ha
  simp [p] at he
  have hn : -(a 0 ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  rw [← he] at hn
  exact (by decide : ¬ (1 : ℤ) ≤ 0) hn
