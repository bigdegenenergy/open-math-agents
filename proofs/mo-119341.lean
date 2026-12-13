import OMAStatements.S_mo_119341

open OMA.S_mo_119341

theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  refine ⟨⟨?_⟩, ⟨(KaehlerDifferential.linearMapEquivDerivation k R).symm⟩⟩
  refine
    { toFun := fun f => Derivation.mk' f.val ?_
      invFun := fun D => ⟨D.toLinearMap, ?_⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun D => Derivation.ext fun _ => rfl
      map_add' := fun f g => Derivation.ext fun _ => rfl
      map_smul' := fun c f => Derivation.ext fun _ => rfl }
  · intro a b
    have h := LinearMap.mem_ker.mp f.property
    have h_ab := congrArg (fun g : R →ₗ[k] R →ₗ[k] M => g a b) h
    change f.val (a * b) - a • f.val b - b • f.val a = 0 at h_ab
    rw [sub_sub, sub_eq_zero] at h_ab
    exact h_ab
  · apply LinearMap.mem_ker.mpr
    ext a b
    change D (a * b) - a • D b - b • D a = 0
    rw [sub_sub, D.leibniz, sub_self]
