import OMAStatements.S_mo_86419

open OMA.S_mo_86419

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  let f : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun g => ⇑g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let φ := SymmetricAlgebra.lift f
  let B : SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₗ[ℝ] W →ₗ[ℝ] (V → W) :=
    LinearMap.mk₂ ℝ (fun s ω => fun a => φ s a • ω)
      (fun s t ω => by funext a; simp [add_smul])
      (fun c s ω => by funext a; simp [smul_smul])
      (fun s ω ν => by funext a; simp [smul_add])
      (fun c s ω => by funext a; simp [smul_comm c])
  refine ⟨TensorProduct.lift B, ?_⟩
  intro i x ω a
  simp only [TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, map_prod, φ,
    SymmetricAlgebra.lift_ι_apply, Finset.prod_apply]
  rfl
