import OMAStatements.S_mo_482098

open OMA.S_mo_482098

theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  constructor
  · intro R S M _ _ _ _ _ _ _
    refine ⟨⟨KaehlerDifferential.linearMapEquivDerivation R S⟩, ?_⟩
    intro d
    refine ⟨d.liftKaehlerDifferential, d.liftKaehlerDifferential_comp_D, ?_⟩
    intro f hf
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro x
    change f (KaehlerDifferential.D R S x) =
      d.liftKaehlerDifferential (KaehlerDifferential.D R S x)
    exact (hf x).trans (d.liftKaehlerDifferential_comp_D x).symm
  · intros
    infer_instance
