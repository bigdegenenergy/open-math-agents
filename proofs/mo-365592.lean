import OMAStatements.S_mo_365592

open CategoryTheory OMA.S_mo_365592

theorem OMA.solution : type_of% @OMA.S_mo_365592.main := by
  intro C D S _ _ _ actC actD phi phiL adj σ hD hS
  constructor
  · intro c₁ c₂ f s
    unfold oplaxMap
    apply adj.homEquiv_naturality_right_square
    have h : (actC.map f).app s ≫ (actC.map (adj.unit.app c₂)).app s =
        (actC.map (adj.unit.app c₁)).app s ≫ (actC.map (phi.map (phiL.map f))).app s := by
      have hn : f ≫ adj.unit.app c₂ = adj.unit.app c₁ ≫ phi.map (phiL.map f) := by
        simpa using adj.unit.naturality f
      simpa only [Functor.map_comp, NatTrans.comp_app] using
        congrArg (fun k => (actC.map k).app s) hn
    rw [← Category.assoc, h, Category.assoc, hD (phiL.map f) s, Category.assoc]
  · intro c s₁ s₂ g
    unfold oplaxMap
    apply adj.homEquiv_naturality_right_square
    have h : (actC.obj c).map g ≫ (actC.map (adj.unit.app c)).app s₂ =
        (actC.map (adj.unit.app c)).app s₁ ≫ (actC.obj (phi.obj (phiL.obj c))).map g :=
      (actC.map (adj.unit.app c)).naturality g
    rw [← Category.assoc, h, Category.assoc, hS (phiL.obj c) g, Category.assoc]
