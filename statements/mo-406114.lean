import Mathlib

/-!
# Integral points in a profinite integral isomorphism class

Source: https://mathoverflow.net/questions/406114

Given a finite type scheme `X` over `ℤ` with a `ℤ̂`-point, does there exist a
finite type scheme `Y` over `ℤ` with an integral point such that the base
changes of `X` and `Y` to `ℤ̂` are isomorphic over `ℤ̂`?
-/

namespace OMA.S_mo_406114

open AlgebraicGeometry CategoryTheory Limits

/-- The profinite integers as the product of the rings of p-adic integers. -/
abbrev ZHat := (p : {n : ℕ // n.Prime}) →
  @PadicInt p.val ⟨p.property⟩

noncomputable abbrev base : Scheme.{0} := Spec (.of ℤ)

noncomputable abbrev profiniteBase : Scheme.{0} := Spec (.of ZHat)

noncomputable def profiniteMap : profiniteBase ⟶ base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ZHat))

theorem main :
    ∀ (X : Scheme.{0}) (f : X ⟶ base),
      LocallyOfFiniteType f → QuasiCompact f →
      (∃ x : profiniteBase ⟶ X, x ≫ f = profiniteMap) →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ base), LocallyOfFiniteType g ∧ QuasiCompact g ∧
      (∃ e : pullback f profiniteMap ≅ pullback g profiniteMap,
        e.hom ≫ pullback.snd g profiniteMap = pullback.snd f profiniteMap) ∧
      (∃ y : base ⟶ Y, y ≫ g = 𝟙 base) := by
  sorry

end OMA.S_mo_406114
