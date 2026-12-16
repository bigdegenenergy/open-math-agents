import OMAStatements.S_mo_175940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro classification
  let k := ULift ℚ
  let R := MvPolynomial (Fin 2) k
  letI : Algebra.Smooth k R := {}
  obtain ⟨I, _, ⟨e⟩⟩ := (classification k R).1 (R × R)
  let f : R × R →ₗ[R] R := (I : Submodule R R).subtype.comp e.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega
