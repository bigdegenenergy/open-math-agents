import OMAStatements.S_mo_437711

open OMA.S_mo_437711

theorem OMA.solution : type_of% @OMA.S_mo_437711.main := by
  intro n X E _ _ _
  have hcont (σ : Equiv.Perm (Fin n)) : Continuous (permAction (X := X) σ) := by
    apply continuous_pi
    intro i
    exact continuous_apply (σ⁻¹ i)
  refine ⟨?_, ?_, hcont, ?_, ?_⟩
  · intro x
    funext i
    simp [permAction, Equiv.Perm.one_apply]
  · intro σ τ x
    funext i
    simp only [permAction, mul_inv_rev, Equiv.Perm.mul_apply]
  · intro hfree σ p hp
    exact hfree σ p.2 (congrArg Prod.snd hp)
  · intro hE σ
    exact ((hcont σ).comp continuous_fst).prodMk ((hE σ).comp continuous_snd)
