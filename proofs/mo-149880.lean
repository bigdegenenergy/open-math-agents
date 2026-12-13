import OMAStatements.S_mo_149880
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

open OMA.S_mo_149880

theorem OMA.solution : type_of% @OMA.S_mo_149880.main := by
  intro Z V _ _ _ _ c K h
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let i := (QuotientAddGroup.lift c.ker c le_rfl).toIntLinearMap
  have hi : Function.Injective i :=
    (QuotientAddGroup.injective_lift_iff c.ker c le_rfl).2 rfl
  let e := IsLocalization.moduleLid (nonZeroDivisors ℤ) ℚ V
  let f := e.toLinearMap.comp (i.baseChange ℚ)
  have hf : Function.Injective f := by
    apply e.injective.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i hi
  letI := Module.Finite.of_injective f hf
  let p := QuotientAddGroup.map c.ker K (AddMonoidHom.id Z) (fun _ hx => h hx)
  have hp : Function.Surjective p := by
    apply QuotientAddGroup.map_surjective_of_surjective
    exact QuotientAddGroup.mk'_surjective K
  let g := p.toIntLinearMap.baseChange ℚ
  have hg : Function.Surjective g := LinearMap.baseChange_surjective ℚ hp
  exact ⟨Module.Finite.of_surjective g hg,
    (LinearMap.finrank_le_finrank_of_surjective hg).trans
      (LinearMap.finrank_le_finrank_of_injective hf)⟩
