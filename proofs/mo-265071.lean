import OMAStatements.S_mo_265071

open CategoryTheory OMA.S_mo_265071

namespace OMA.P_mo_265071

variable (k : Type*) [Field k] {C : Type*} [Category C]
  [Preadditive C] [Linear k C]

noncomputable def shiftHomEquiv (shift : C ≌ C)
    [shift.functor.Additive] [shift.functor.Linear k] (A B : C) :
    (A ⟶ B) ≃ₗ[k] (shift.functor.obj A ⟶ shift.functor.obj B) :=
  LinearEquiv.ofBijective (shift.functor.mapLinearMap k)
    (shift.fullyFaithfulFunctor.map_bijective A B)

noncomputable def shiftedPairing (shift tau : C ≌ C)
    [shift.functor.Additive] [shift.functor.Linear k]
    (serre : SerreDuality k (tau.functor ⋙ shift.functor)) (X Y : C) :
    (X ⟶ shift.functor.obj Y) ≃ₗ[k] Module.Dual k (Y ⟶ tau.functor.obj X) :=
  (serre.pairing X (shift.functor.obj Y)).trans
    (shiftHomEquiv k shift Y (tau.functor.obj X)).dualMap

end OMA.P_mo_265071

theorem OMA.solution : type_of% @OMA.S_mo_265071.main := by
  intro k fieldK C catC preadditiveC linearC shift tau shiftAdd shiftLinear finiteHom serre
  let pairing := OMA.P_mo_265071.shiftedPairing k shift tau serre
  refine ⟨⟨pairing, ?_⟩, ?_⟩
  · intro X X' Y Y' a b f g
    change serre.pairing X' (shift.functor.obj Y')
        (a ≫ f ≫ shift.functor.map b) (shift.functor.map g) =
      serre.pairing X (shift.functor.obj Y) f
        (shift.functor.map (b ≫ g ≫ tau.functor.map a))
    simpa only [Functor.comp_map, Functor.map_comp] using
      serre.natural a (shift.functor.map b) f (shift.functor.map g)
  · intro X Y
    letI : FiniteDimensional k (Y ⟶ tau.functor.obj X) := finiteHom Y (tau.functor.obj X)
    exact ⟨(pairing X Y).trans (Module.finBasis k (Y ⟶ tau.functor.obj X)).toDualEquiv.symm⟩
