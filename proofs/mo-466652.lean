import OMAStatements.S_mo_466652
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

open OMA.S_mo_466652

namespace OMA.P_mo_466652

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

lemma key {C : Type u} [Category.{v} C] {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ C) (hF : ∀ j, ∃ k, IsEmpty (F.obj k ⟶ F.obj j)) (Y : C) :
    IsEmpty (Ind.yoneda.obj Y ≅ colimit (F ⋙ Ind.yoneda)) := by
  constructor
  intro e
  let G := Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op Y)
  have hc : IsColimit (G.mapCocone (colimit.cocone (F ⋙ Ind.yoneda))) :=
    isColimitOfPreserves G (colimit.isColimit _)
  let x : G.obj (colimit (F ⋙ Ind.yoneda)) :=
    (G.map e.hom) ((Ind.yonedaCompInclusion.inv.app Y).app (op Y) (𝟙 Y))
  obtain ⟨j, z, -⟩ := Types.jointly_surjective_of_isColimit hc x
  obtain ⟨k, hk⟩ := hF j
  let h : Y ⟶ F.obj j := (Ind.yonedaCompInclusion.hom.app (F.obj j)).app (op Y) z
  exact hk.false ((Ind.yoneda (C := C)).preimage (colimit.ι (F ⋙ Ind.yoneda) k ≫ e.inv) ≫ h)

lemma no_hom1 (n : ℕ) (f : ZMod (2 ^ n) →+* ZMod (2 ^ (n + 1))) : False := by
  have h := map_natCast f (2 ^ n)
  rw [ZMod.natCast_self, map_zero, eq_comm, ZMod.natCast_eq_zero_iff] at h
  have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 h
  omega

noncomputable def R1 (n : ℕ) : CommRingCat.{0} := CommRingCat.of (ZMod (2 ^ n))

noncomputable def F1 : ℕ ⥤ Scheme.{0} :=
  Functor.ofSequence (X := fun n => Spec (R1 n)) (fun n => Spec.map (CommRingCat.ofHom
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)))))

lemma F1_empty (j : ℕ) : ∃ k, IsEmpty (F1.obj k ⟶ F1.obj j) := by
  refine ⟨j + 1, ⟨fun f => ?_⟩⟩
  exact no_hom1 j (Spec.fullyFaithful.preimage f).unop.hom

noncomputable def A2 (n : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (Localization.Away ((n.factorial : ℕ) : ℤ))

lemma unit2 (n : ℕ) :
    IsUnit (algebraMap ℤ (Localization.Away (((n + 1).factorial : ℕ) : ℤ))
      ((n.factorial : ℕ) : ℤ)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    (((n + 1).factorial : ℕ) : ℤ)) (((n + 1).factorial : ℕ) : ℤ)
  rw [Nat.factorial_succ, Nat.cast_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

noncomputable def phi2 (n : ℕ) : A2 n ⟶ A2 (n + 1) :=
  CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away ((n.factorial : ℕ) : ℤ))
    ((n.factorial : ℕ) : ℤ) (unit2 n))

noncomputable def F2 : ℕ ⥤ Scheme.{0}ᵒᵖ :=
  Functor.ofSequence (X := fun n => op (Spec (A2 n))) (fun n => (Spec.map (phi2 n)).op)

lemma no_hom2 (j : ℕ)
    (f : Localization.Away ((((j.factorial + 1).factorial : ℕ) : ℤ)) →+*
      Localization.Away (((j.factorial : ℕ) : ℤ))) : False := by
  have hcop : Nat.Coprime j.factorial (j.factorial + 1) := by
    rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
  have hu : IsUnit ((Int.castRingHom (ZMod (j.factorial + 1))) ((j.factorial : ℕ) : ℤ)) := by
    have := (ZMod.unitOfCoprime j.factorial hcop).isUnit
    simpa using this
  let ψ := IsLocalization.Away.lift (S := Localization.Away ((j.factorial : ℕ) : ℤ))
    ((j.factorial : ℕ) : ℤ) hu
  have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    ((((j.factorial + 1).factorial : ℕ) : ℤ))) ((((j.factorial + 1).factorial : ℕ) : ℤ))
  have h2 := (h1.map f).map ψ
  have h3 := eq_intCast ((ψ.comp f).comp (algebraMap ℤ (Localization.Away
    ((((j.factorial + 1).factorial : ℕ) : ℤ))))) ((((j.factorial + 1).factorial : ℕ) : ℤ))
  simp only [RingHom.comp_apply, Int.cast_natCast] at h3
  rw [h3, (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial (by omega) le_rfl),
    isUnit_zero_iff] at h2
  have h4 : ((1 : ℕ) : ZMod (j.factorial + 1)) = 0 := by simpa using h2.symm
  rw [ZMod.natCast_eq_zero_iff] at h4
  have := Nat.le_of_dvd one_pos h4
  have := Nat.factorial_pos j
  omega

lemma F2_empty (j : ℕ) : ∃ k, IsEmpty (F2.obj k ⟶ F2.obj j) := by
  refine ⟨j.factorial + 1, ⟨fun f => ?_⟩⟩
  exact no_hom2 j (Spec.fullyFaithful.preimage f.unop).unop.hom

end OMA.P_mo_466652

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_466652.main := by
  refine ⟨⟨⟨Ind.yoneda.fullyFaithful⟩, ⟨.ofFullyFaithful _⟩, inferInstance⟩,
    ⟨⟨Ind.yoneda.fullyFaithful.rightOp⟩, inferInstance⟩, ?_, ?_⟩
  · exact ⟨colimit (OMA.P_mo_466652.F1 ⋙ Ind.yoneda), fun Y =>
      OMA.P_mo_466652.key _ OMA.P_mo_466652.F1_empty Y⟩
  · refine ⟨op (colimit (OMA.P_mo_466652.F2 ⋙ Ind.yoneda)), fun Y => ⟨fun e => ?_⟩⟩
    exact (OMA.P_mo_466652.key _ OMA.P_mo_466652.F2_empty (op Y)).false e.unop.symm
