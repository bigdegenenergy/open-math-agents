import OMAStatements.S_mo_374132

open OMA.S_mo_374132

theorem OMA.solution : type_of% @OMA.S_mo_374132.main := by
  intro K R M N _ _ _ _ _ _ _ _ _ _ _ φ ψ hφ
  refine ⟨⟨φ.prod ψ, ?_, fun _ => rfl⟩, ?_⟩
  · intro x y h
    exact hφ (congrArg Prod.fst h)
  · intro ι F _ _ _ ψs
    let family : R →⋆ₐ[K] (∀ i, F i) :=
      { toFun := fun r i => ψs i r
        map_one' := funext fun i => map_one (ψs i)
        map_mul' := fun x y => funext fun i => map_mul (ψs i) x y
        map_zero' := funext fun i => map_zero (ψs i)
        map_add' := fun x y => funext fun i => map_add (ψs i) x y
        commutes' := fun k => funext fun i => (ψs i).commutes k
        map_star' := fun x => funext fun i => map_star (ψs i) x }
    refine ⟨φ.prod family, ?_, fun _ => rfl⟩
    intro x y h
    exact hφ (congrArg Prod.fst h)
