import OMAReductions.R_wp_finite_lattice_representation_problem_R2

theorem OMA.solution : OMA.R_wp_finite_lattice_representation_problem_R2.H2 := by
  intro G _ _ H
  refine ⟨G ⧸ H, inferInstance, inferInstance, ((1 : G) : G ⧸ H), ?_, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, by simp⟩
  · ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.eq, mul_one, inv_mem_iff]
