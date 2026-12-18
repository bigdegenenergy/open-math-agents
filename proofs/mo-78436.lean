import OMAStatements.S_mo_78436

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OMA.S_mo_78436

namespace OMA.P_mo_78436

noncomputable section

private abbrev topGerm (X : Scheme) (x : X) :
    Γ(X, ⊤) ⟶ X.presheaf.stalk x :=
  X.presheaf.germ ⊤ x (by simp)

private lemma topGerm_naturality {V X : Scheme} (f : V ⟶ X) (v : V) :
    topGerm X (f v) ≫ f.stalkMap v = f.appTop ≫ topGerm V v :=
  f.germ_stalkMap ⊤ v (by simp)

private lemma injective_appTop {V X : Scheme} [IsIntegral X] (f : V ⟶ X)
    (v : V) [IsIso (f.stalkMap v)] : Function.Injective f.appTop := by
  intro a b hab
  apply germ_injective_of_isIntegral X (f v) (show f v ∈ (⊤ : X.Opens) by simp)
  apply (asIso (f.stalkMap v)).commRingCatIsoToRingEquiv.injective
  change (topGerm X (f v) ≫ f.stalkMap v) a = (topGerm X (f v) ≫ f.stalkMap v) b
  rw [topGerm_naturality, CommRingCat.comp_apply, CommRingCat.comp_apply, hab]

private lemma fractionRing_at_generic (X : Scheme) [IsIntegral X] [IsAffine X]
    (x : X) (hx : IsGenericPoint x Set.univ) :
    letI : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := (topGerm X x).hom.toAlgebra
    IsFractionRing Γ(X, ⊤) (X.presheaf.stalk x) := by
  obtain rfl : x = genericPoint X := hx.eq (genericPoint_spec X)
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  exact functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)

/-- Properness makes global sections integral over the target. Birationality embeds
them in its function field, so an integrally closed affine target has all of them. -/
private lemma surjective_appTop {V X : Scheme} [IsIntegral V] [IsIntegral X] [IsAffine X]
    [IsIntegrallyClosed Γ(X, ⊤)] (f : V ⟶ X) (hf : ProperBirational f) :
    Function.Surjective f.appTop := by
  obtain ⟨hproper, v, _, hx, hstalk⟩ := hf
  let : IsProper f := hproper
  let : IsIso (f.stalkMap v) := hstalk
  let : Algebra Γ(X, ⊤) Γ(V, ⊤) := f.appTop.hom.toAlgebra
  let : Algebra Γ(X, ⊤) (X.presheaf.stalk (f v)) := (topGerm X (f v)).hom.toAlgebra
  let : IsFractionRing Γ(X, ⊤) (X.presheaf.stalk (f v)) := fractionRing_at_generic X (f v) hx
  let e := (asIso (f.stalkMap v)).commRingCatIsoToRingEquiv
  let pull : Γ(V, ⊤) →ₐ[Γ(X, ⊤)] (X.presheaf.stalk (f v)) :=
    { e.symm.toRingHom.comp (topGerm V v).hom with
      commutes' := fun a => by
        apply e.injective
        change e (e.symm (topGerm V v (f.appTop a))) = e (topGerm X (f v) a)
        rw [e.apply_symm_apply]
        change (f.appTop ≫ topGerm V v) a = (topGerm X (f v) ≫ f.stalkMap v) a
        rw [topGerm_naturality] }
  have hIntegral := isIntegral_appTop_of_universallyClosed f
  intro b
  have hb : IsIntegral Γ(X, ⊤) b := hIntegral b
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hb.map pull)
  refine ⟨a, ?_⟩
  apply germ_injective_of_isIntegral V v (show v ∈ (⊤ : V.Opens) by simp)
  apply e.symm.injective
  change pull (f.appTop a) = pull b
  rw [← pull.commutes a] at ha
  exact ha

private lemma variety_of_smooth_affine {S X : Scheme} [IsAffine S] [IsAffine X]
    [IsIntegral X] (s : X ⟶ S) [Smooth s] : IsVariety s :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma identity_resolution {S X : Scheme} (s : X ⟶ S)
    (hv : IsVariety s) (hs : Smooth s) : HasResolution s := by
  let : IsIntegral X := hv.1
  refine ⟨X, s, 𝟙 X, hv, hs, Category.id_comp s, inferInstance, genericPoint X,
    genericPoint_spec X, ?_, ?_⟩
  · simpa using genericPoint_spec X
  · infer_instance

private abbrev F := ZMod 2
private abbrev R := Polynomial F
private abbrev L := Localization.Away (Polynomial.X : R)
private abbrev A : Scheme := Spec (CommRingCat.of R)
private abbrev G : Scheme := Spec (CommRingCat.of L)
private abbrev j : G ⟶ A := Spec.map (CommRingCat.ofHom (algebraMap R L))
private abbrev sA : A ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F R))
private abbrev xCoord : Γ(A, ⊤) := (Scheme.ΓSpecIso (.of R)).inv Polynomial.X

private lemma unit_on_punctured_line : IsUnit (j.appTop xCoord) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := L) (Polynomial.X : R)
  have he := congrArg (fun k : CommRingCat.of R ⟶ Γ(G, ⊤) => k Polynomial.X)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R L)))
  exact he ▸ h.map (Scheme.ΓSpecIso (.of L)).inv.hom

private lemma coordinate_ne_one : xCoord ≠ 1 := by
  intro h
  let e : Γ(A, ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have he : e xCoord = Polynomial.X := e.apply_symm_apply Polynomial.X
  have hx : (Polynomial.X : R) = 1 := by rw [← he, h, map_one]
  have hc := congrArg (fun p : R => p.coeff 1) hx
  simp [Polynomial.coeff_one] at hc

private lemma only_unit_on_line (a : Γ(A, ⊤)) (ha : IsUnit a) : a = 1 := by
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp (ha.map e)
  have h01 : ∀ c : F, c = 0 ∨ c = 1 := by decide
  have hc1 : c = 1 := (h01 c).resolve_left hc.ne_zero
  apply e.injective
  rw [map_one, ← he, hc1, map_one]

private theorem no_common_resolution
    (h : type_of% @OMA.S_mo_78436.main) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsDomain L := Localization.Away.isDomain Polynomial.X_ne_zero
  let : Smooth sA := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    change (algebraMap F R).Smooth
    rw [RingHom.smooth_algebraMap, Algebra.smooth_iff]
    exact ⟨Algebra.FormallySmooth.polynomial F, Algebra.FinitePresentation.polynomial F F⟩
  let sG := j ≫ sA
  have : Smooth sG := inferInstanceAs (Smooth (j ≫ sA))
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  have hA := variety_of_smooth_affine sA
  have hG := variety_of_smooth_affine sG
  obtain ⟨V, t, f, g, hv, _, _, _, hf, hg⟩ :=
    h F 2 Nat.prime_two A G sA sG hA hG (j.birationalOver sA sG rfl).symm
      (identity_resolution sA hA inferInstance) (identity_resolution sG hG inferInstance)
  let : IsIntegral V := hv.1
  let : IsIntegrallyClosed Γ(A, ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  obtain ⟨v, hfv⟩ := surjective_appTop f hf (g.appTop (j.appTop xCoord))
  have hfvUnit : IsUnit (f.appTop v) := hfv.symm ▸ unit_on_punctured_line.map g.appTop.hom
  have hinj : Function.Injective f.appTop := by
    obtain ⟨_, w, _, _, hw⟩ := hf
    exact injective_appTop f w
  let e := RingEquiv.ofBijective f.appTop.hom ⟨hinj, surjective_appTop f hf⟩
  have hvUnit : IsUnit v := by
    have hu := hfvUnit.map e.symm
    change IsUnit (e.symm (e v)) at hu
    simpa only [RingEquiv.symm_apply_apply] using hu
  have hv1 := only_unit_on_line v hvUnit
  obtain ⟨_, w, _, _, hw⟩ := hg
  have hgInj := injective_appTop g w
  have hjInj := injective_appTop j (g w)
  apply coordinate_ne_one
  apply hjInj
  apply hgInj
  simpa only [hv1, map_one] using hfv.symm

end

end OMA.P_mo_78436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78436.main) :=
  OMA.P_mo_78436.no_common_resolution
