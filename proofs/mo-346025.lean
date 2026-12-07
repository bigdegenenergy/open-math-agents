import OMAStatements.S_mo_346025

open OMA.S_mo_346025
open CategoryTheory

namespace OMA.P_mo_346025

abbrev K := ZMod 2
abbrev G := Multiplicative (K × K)
abbrev M := Rep.trivial K G K

noncomputable def coeff : (K × K) →ₗ[K] (Additive G →+ K) where
  toFun v :=
    { toFun := fun x => v.1 * x.toMul.toAdd.1 + v.2 * x.toMul.toAdd.2
      map_zero' := by change v.1 * 0 + v.2 * 0 = 0; simp
      map_add' := by
        intro x y
        change v.1 * (x.toMul.toAdd.1 + y.toMul.toAdd.1) +
          v.2 * (x.toMul.toAdd.2 + y.toMul.toAdd.2) = _
        change _ = (v.1 * x.toMul.toAdd.1 + v.2 * x.toMul.toAdd.2) +
          (v.1 * y.toMul.toAdd.1 + v.2 * y.toMul.toAdd.2)
        ring }
  map_add' := by
    intro v w
    apply AddMonoidHom.ext
    intro x
    change (v.1 + w.1) * x.toMul.toAdd.1 + (v.2 + w.2) * x.toMul.toAdd.2 =
      (v.1 * x.toMul.toAdd.1 + v.2 * x.toMul.toAdd.2) +
      (w.1 * x.toMul.toAdd.1 + w.2 * x.toMul.toAdd.2)
    ring
  map_smul' := by
    intro c v
    apply AddMonoidHom.ext
    intro x
    change (c * v.1) * x.toMul.toAdd.1 + (c * v.2) * x.toMul.toAdd.2 =
      c * (v.1 * x.toMul.toAdd.1 + v.2 * x.toMul.toAdd.2)
    ring

lemma coeff_inj : Function.Injective coeff := by
  intro v w h
  apply Prod.ext
  · have hh := DFunLike.congr_fun h (Additive.ofMul (Multiplicative.ofAdd (1, 0)))
    change v.1 * 1 + v.2 * 0 = w.1 * 1 + w.2 * 0 at hh
    simpa using hh
  · have hh := DFunLike.congr_fun h (Additive.ofMul (Multiplicative.ofAdd (0, 1)))
    change v.1 * 0 + v.2 * 1 = w.1 * 0 + w.2 * 1 at hh
    simpa using hh

lemma lower : 2 ≤ Module.finrank K (((Ext K (Rep K G) 1).obj (Opposite.op M)).obj M) := by
  let e := (groupCohomologyIsoExt M 1).symm ≪≫
    groupCohomology.H1IsoOfIsTrivial M
  rw [e.toLinearEquiv.finrank_eq]
  change 2 ≤ Module.finrank K (Additive G →+ K)
  let f : (Additive G →+ K) →ₗ[K] (Additive G → K) :=
    { toFun := fun x => x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  letI : FiniteDimensional K (Additive G →+ K) :=
    FiniteDimensional.of_injective f DFunLike.coe_injective
  have h := LinearMap.finrank_le_finrank_of_injective coeff_inj
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact h

lemma upper : Module.finrank K (tateCohomology ((Rep.ihom M).obj M) 0) ≤ 1 := by
  let A := (Rep.ihom M).obj M
  let C := tateComplex A
  let e : C.X 0 ≅ ModuleCat.of K A := groupCohomology.cochainsIso₀ A
  have he : Module.finrank K (C.X 0) = 1 := by
    rw [e.toLinearEquiv.finrank_eq]
    change Module.finrank K (K →ₗ[K] K) = 1
    rw [Module.finrank_linearMap_self, Module.finrank_self]
  letI : FiniteDimensional K (ModuleCat.of K A) := by
    change FiniteDimensional K (K →ₗ[K] K)
    infer_instance
  letI : FiniteDimensional K (C.X 0) := FiniteDimensional.of_injective
    e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective
  have hi : Function.Injective (C.iCycles 0).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  letI : FiniteDimensional K (C.cycles 0) := FiniteDimensional.of_injective _ hi
  have hs : Function.Surjective (C.homologyπ 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  change Module.finrank K (C.homology 0) ≤ 1
  calc
    _ ≤ Module.finrank K (C.cycles 0) := LinearMap.finrank_le_finrank_of_surjective hs
    _ ≤ Module.finrank K (C.X 0) := LinearMap.finrank_le_finrank_of_injective hi
    _ = 1 := he

end OMA.P_mo_346025

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346025.main) := by
  intro h
  open OMA.P_mo_346025 in
    have hh := h K G M 0
    have hl := lower
    have hu := upper
    omega
