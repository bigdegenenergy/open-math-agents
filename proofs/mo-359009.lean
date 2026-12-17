import OMAStatements.S_mo_359009

open OMA.S_mo_359009

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h1 h2
  have hA : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · intro hf φ
      apply (h1 φ).1
      simp [hf]
    · intro hs
      apply (Module.forall_dual_apply_eq_zero_iff ℝ fiber).1
      intro φ
      have h3 := (h1 φ).2 (hs φ)
      simpa using h3
  have hB : fiber = 0 ↔ psi 1 ≠ 0 := by
    constructor
    · intro hf h0
      obtain ⟨φ, hφ⟩ := (h2 1).1 h0
      simp [hf] at hφ
    · intro hne
      by_contra hf
      have h4 : ¬ ∀ φ : Module.Dual ℝ H, φ fiber = 0 :=
        fun h => hf ((Module.forall_dual_apply_eq_zero_iff ℝ fiber).1 h)
      push_neg at h4
      obtain ⟨φ, hφ⟩ := h4
      apply hne
      apply (h2 1).2
      refine ⟨(φ fiber)⁻¹ • φ, ?_⟩
      simp [hφ]
  exact ⟨hA, hA.symm.trans hB, hA.trans LinearMap.dualMap_surjective_iff⟩
