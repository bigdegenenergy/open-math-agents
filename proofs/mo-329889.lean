import OMAStatements.S_mo_329889

open OMA.S_mo_329889 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  intro C D _ _ F G adj hReflects
  letI := hReflects
  constructor
  · intro hEquiv M
    letI := hEquiv
    infer_instance
  · intro hUnit
    letI : ∀ M, IsIso (adj.unit.app M) := hUnit
    letI : ∀ Y, IsIso (adj.counit.app Y) := fun Y => by
      letI : IsIso (G.map (adj.counit.app Y)) :=
        isIso_of_hom_comp_eq_id _ (adj.right_triangle_components Y)
      exact isIso_of_reflects_iso (adj.counit.app Y) G
    exact adj.toEquivalence.isEquivalence_inverse
