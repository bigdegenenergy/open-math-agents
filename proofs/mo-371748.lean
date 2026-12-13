import OMAStatements.S_mo_371748

open OMA.S_mo_371748

theorem OMA.solution : type_of% @OMA.S_mo_371748.main := by
  constructor
  · intro k G V _ _ _ _
    exact ⟨MonoidAlgebra.lift k (V →ₗ[k] V) G⟩
  · intro k G V W _ _ _ _ _ _ ρV ρW f
    constructor
    · intro h a
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        simpa only [MonoidAlgebra.lift_of] using h g
      | add x y hx hy =>
        simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
      | smul r x hx =>
        simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]
    · intro h g
      simpa only [MonoidAlgebra.lift_of] using h (MonoidAlgebra.of k G g)
