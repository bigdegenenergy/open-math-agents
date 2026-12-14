import OMAStatements.S_mo_310447

open OMA.S_mo_310447

theorem OMA.solution : type_of% @OMA.S_mo_310447.main := by
  intro k G V _ _ _ _ _ _
  let eval (f : equivHom k G V) : fixedSubmodule k G V :=
    ⟨f.1 1, fun g => f.2 g 1⟩
  let lift (v : fixedSubmodule k G V) : equivHom k G V := by
    refine ⟨{ toFun := fun c => c • (v : V)
              map_add' := fun a b => add_smul a b (v : V)
              map_smul' := ?_ }, ?_⟩
    · intro a b
      change (a * b) • (v : V) = a • (b • (v : V))
      exact mul_smul a b (v : V)
    · intro g c
      change g • (c • (v : V)) = c • (v : V)
      rw [smul_comm g c (v : V), v.2 g]
  refine ⟨{ toFun := eval
            invFun := lift
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_
            map_smul' := ?_ }, fun f => rfl⟩
  · intro f h
    apply Subtype.ext
    rfl
  · intro c f
    apply Subtype.ext
    rfl
  · intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    change c • f.1 1 = f.1 c
    simpa [smul_eq_mul] using (f.1.map_smul c (1 : k)).symm
  · intro v
    apply Subtype.ext
    exact one_smul k (v : V)
