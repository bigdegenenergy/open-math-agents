import OMAStatements.S_mo_219510

-- Credit: @bigdegenenergy

open scoped TensorProduct

private theorem unitsToPic_surjective (R : Type*) [CommRing R] [IsNoetherianRing R] :
    Function.Surjective (Submodule.unitsToPic R (FractionRing R)) := by
  -- The total quotient ring is Noetherian and semilocal, so its Picard group is trivial.
  have : IsFractionRing (FractionRing R) (FractionRing R) :=
    IsFractionRing.self_iff_nonZeroDivisors_eq_isUnit.mpr
      (IsFractionRing.nonZeroDivisors_eq_isUnit R (FractionRing R))
  apply MonoidHom.range_eq_top.mp
  rw [Submodule.range_unitsToPic, CommRing.relPic_eq_top]

theorem OMA.solution : type_of% @OMA.S_mo_219510.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ L
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing A _
  exact unitsToPic_surjective (A ⊗[k] B) L
