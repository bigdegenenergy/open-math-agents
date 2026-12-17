import OMAStatements.S_mo_71001

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open OMA.S_mo_71001

namespace OMA.P_mo_71001

abbrev R := ZMod 4
abbrev K := ZMod 2

def reduction : R →+* K := ZMod.castHom (by decide : 2 ∣ 4) K

noncomputable abbrev restriction : ModuleCat.{0} K ⥤ ModuleCat.{0} R :=
  ModuleCat.restrictScalars reduction

lemma restriction_full : restriction.Full where
  map_surjective {X Y} g := by
    let f : X →ₗ[K] Y :=
      { toFun := fun x => g x
        map_add' := fun x y => g.hom.map_add x y
        map_smul' := by
          intro k x
          obtain ⟨r, rfl⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) k
          exact g.hom.map_smul r x }
    refine ⟨ModuleCat.homEquiv.symm f, ?_⟩
    ext x
    rfl

noncomputable def diagonalIso :
    (𝟭 (ModuleCat.{0} K)) ⋙ restriction ≅ (𝟭 (ModuleCat.{0} K)) ⋙ restriction :=
  Iso.refl _

/-- The pullback of a fully faithful functor along itself is presented by the diagonal. -/
lemma diagonal_pullback : PresentsIsoPullback diagonalIso := by
  let := restriction_full
  constructor
  · intro U V i
    refine ⟨U, Iso.refl U, restriction.preimageIso i, ?_⟩
    change restriction.map (𝟙 U) ≫ i.hom =
      𝟙 (restriction.obj U) ≫ restriction.map (restriction.preimage i.hom)
    simp
  · intro X Y a b hab
    change restriction.map a ≫ 𝟙 (restriction.obj Y) =
      𝟙 (restriction.obj X) ≫ restriction.map b at hab
    have eq : a = b := restriction.map_injective (by simpa using hab)
    subst b
    exact ⟨a, ⟨rfl, rfl⟩, fun d hd => hd.1⟩

abbrev V : ModuleCat.{0} K := ModuleCat.of K K
noncomputable abbrev S : ModuleCat.{0} R := restriction.obj V
abbrev T : ModuleCat.{0} R := ModuleCat.of R R

def inclusionFn (x : K) : R := if x = 0 then 0 else 2

noncomputable def inclusion : S ⟶ T :=
  ModuleCat.homEquiv.symm {
    toFun := inclusionFn
    map_add' := show ∀ x y : K, inclusionFn (x + y) = inclusionFn x + inclusionFn y by decide
    map_smul' := show ∀ (r : R) (x : K),
      inclusionFn (reduction r * x) = r * inclusionFn x by decide }

noncomputable def projection : T ⟶ S :=
  ModuleCat.homEquiv.symm {
    toFun := reduction
    map_add' := reduction.map_add
    map_smul' := reduction.map_mul }

/-- The quotient of the regular module by its subgroup of order two gives the extension. -/
noncomputable abbrev extension : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk inclusion projection (by
    ext x
    change reduction (inclusionFn x) = 0
    exact (show ∀ x : K, reduction (inclusionFn x) = 0 by decide) x)

lemma extension_exact : extension.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact inclusionFn reduction
    intro y
    change reduction y = 0 ↔ ∃ x : K, inclusionFn x = y
    exact (show ∀ y : R, reduction y = 0 ↔ ∃ x : K, inclusionFn x = y by decide) y
  · change Function.Injective inclusionFn
    exact (show ∀ x y : K, inclusionFn x = inclusionFn y → x = y by decide)
  · change Function.Surjective reduction
    exact ZMod.castHom_surjective (by decide : 2 ∣ 4)

lemma no_section (s : S ⟶ T) (hs : s ≫ projection = 𝟙 S) : False := by
  have hproj : reduction (s (1 : K)) = 1 :=
    congrArg (fun f : S ⟶ S => f (1 : K)) hs
  have hmul : (2 : R) * s (1 : K) = 0 := by
    have hm := s.hom.map_smul (2 : R) (1 : K)
    change s (reduction 2 * 1) = 2 * s (1 : K) at hm
    have htwo : reduction 2 * 1 = 0 := by decide
    calc
      (2 : R) * s (1 : K) = s (reduction 2 * 1) := hm.symm
      _ = s 0 := congrArg (fun x : K => (s x : R)) htwo
      _ = 0 := s.hom.map_zero
  exact (show ∀ r : R, reduction r = 1 → 2 * r ≠ 0 by decide) _ hproj hmul

lemma nonzero_extension [HasExt.{0} (ModuleCat.{0} R)] :
    extension_exact.extClass ≠ 0 := by
  intro hz
  have hz' : (Ext.mk₀ (𝟙 S)).comp extension_exact.extClass (zero_add 1) = 0 := by
    rw [Ext.mk₀_id_comp, hz]
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S extension_exact
    (Ext.mk₀ (𝟙 S)) (zero_add 1) hz'
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective S T).surjective x
  exact no_section s ((Ext.mk₀_bijective S S).injective (by
    simpa only [Ext.mk₀_comp_mk₀] using hx))

end OMA.P_mo_71001

open OMA.P_mo_71001

/-- Exactness at the degree one group in the base would force the extension to vanish. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71001.main) := by
  intro h
  specialize h restriction restriction (𝟭 (ModuleCat.{0} K)) (𝟭 (ModuleCat.{0} K))
    diagonalIso diagonal_pullback V V
  obtain ⟨δ, _, hex⟩ := h
  have : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughInjectives.{0} _
  have : HasExt.{0} (ModuleCat.{0} K) := hasExt_of_enoughInjectives.{0} _
  let c : Ext S S 1 := extension_exact.extClass
  obtain ⟨p, hp⟩ := ((hex 1).2.1 c).mp (Ext.eq_zero_of_projective (δ 1 c))
  have hleft : p.1 = 0 := Ext.eq_zero_of_projective p.1
  have hright : p.2 = 0 := Ext.eq_zero_of_projective p.2
  have hpzero : p = 0 := Prod.ext hleft hright
  rw [hpzero] at hp
  apply nonzero_extension
  change c = 0
  simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, Ext.zero_comp, Ext.comp_zero, sub_zero]
    using hp.symm
