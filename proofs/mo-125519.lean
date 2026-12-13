import OMAStatements.S_mo_125519

open OMA.S_mo_125519

namespace OMA.P_mo_125519

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

-- 1. Finality of Opens.map and pullback of structureModule

instance opensMap_final {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Functor.Final (Opens.map f.base) where
  out U := by
    let term : StructuredArrow U (Opens.map f.base) :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE le_top)
    letI : ∀ A : StructuredArrow U (Opens.map f.base), Unique (A ⟶ term) := fun A ↦
      ⟨⟨StructuredArrow.homMk (homOfLE le_top)⟩, fun _ ↦ by ext; apply Subsingleton.elim⟩
    letI : HasTerminal (StructuredArrow U (Opens.map f.base)) :=
      hasTerminal_of_unique term
    exact isConnected_of_hasTerminal (StructuredArrow U (Opens.map f.base))

noncomputable def pullbackUnitIsoOfFinal {C : Type*} [Category* C]
    {D : Type*} [Category* D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    [Functor.IsContinuous F J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    (hadj : (SheafOfModules.pushforward.{u} φ).IsRightAdjoint)
    (hfin : F.Final) :
    (SheafOfModules.pullback.{u} φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R := by
  letI := hadj
  letI := hfin
  have hiso : IsIso (SheafOfModules.pullbackObjUnitToUnit φ) := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    rw [← ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).homEquiv _ _).bijective.of_comp_iff',
      ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
    convert! (SheafOfModules.bijective_pushforwardSections φ M).comp
      (SheafOfModules.unitHomEquiv _).bijective
    ext g : 1
    dsimp
    rw [SheafOfModules.pushforwardSections_unitHomEquiv, EmbeddingLike.apply_eq_iff_eq,
      Adjunction.homEquiv_naturality_right,
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  exact @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit φ) hiso

noncomputable def pullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X :=
  pullbackUnitIsoOfFinal f.toRingCatSheafHom
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint (opensMap_final f)

-- 2. Scalar multiplication on Scheme.Modules

noncomputable def scalarMul {X : Scheme.{u}} (r : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M where
  val.app U := ModuleCat.ofHom
    { toFun := fun x ↦
        (X.ringCatSheaf.obj.map ((homOfLE (le_top : U.unop ≤ ⊤)).op :
          Opposite.op (⊤ : X.Opens) ⟶ U) r) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun s x ↦ by
        rw [← mul_smul, ← mul_smul]
        congr 1
        have hmul : ∀ a b : Γ(X, U.unop), a * b = b * a := mul_comm
        exact hmul _ s }
  val.naturality {U V} i := by
    ext x
    let rU := X.ringCatSheaf.obj.map ((homOfLE (le_top : U.unop ≤ ⊤)).op :
      Opposite.op (⊤ : X.Opens) ⟶ U) r
    let rV := X.ringCatSheaf.obj.map ((homOfLE (le_top : V.unop ≤ ⊤)).op :
      Opposite.op (⊤ : X.Opens) ⟶ V) r
    have hmap : X.ringCatSheaf.obj.map i rU = rV := by
      have hcomp : X.ringCatSheaf.obj.map ((homOfLE (le_top : U.unop ≤ ⊤)).op :
            Opposite.op (⊤ : X.Opens) ⟶ U) ≫
          X.ringCatSheaf.obj.map i =
          X.ringCatSheaf.obj.map ((homOfLE (le_top : V.unop ≤ ⊤)).op :
            Opposite.op (⊤ : X.Opens) ⟶ V) := by
        rw [← Functor.map_comp]
        rfl
      exact ConcreteCategory.congr_hom hcomp r
    have hmain : rV • M.val.map i x = M.val.map i (rU • x) := by
      rw [M.val.map_smul, hmap]
    exact hmain

lemma eq_scalarMul_of_unitHom {X : Scheme.{u}}
    (f : structureModule X ⟶ structureModule X) :
    f = scalarMul (f.app ⊤ (1 : Γ(X, ⊤))) (structureModule X) := by
  ext U x
  let x' : Γ(X, U) := x
  let fx : Γ(X, ⊤) := f.app ⊤ (1 : Γ(X, ⊤))
  let lhs : Γ(X, U) := f.app U x
  let oneU : Γ(structureModule X, U) := (1 : Γ(X, U))
  let f1 : Γ(X, U) := f.app U oneU
  let rhs : Γ(X, U) := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op fx * x'
  have hR : (scalarMul fx (structureModule X)).app U x = rhs := rfl
  have hlin : lhs = x' * f1 := by
    have h : f.app U (x' • oneU) = x' • f.app U oneU := f.app_smul x' oneU
    have hm : x' • oneU = x := mul_one x'
    rw [hm] at h
    exact h
  have hnat : f1 = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op fx := by
    have h := ConcreteCategory.congr_hom
      (f.val.naturality (homOfLE (le_top : U ≤ ⊤)).op) (1 : Γ(X, ⊤))
    have h1 : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(X, ⊤)) = (1 : Γ(X, U)) :=
      map_one _
    dsimp only [f1, oneU]
    rw [← h1]
    exact h
  have hmain : lhs = rhs := by
    rw [hlin, hnat]
    exact mul_comm x' _
  exact hmain.trans hR.symm

lemma pullback_map_scalarMul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (r : Γ(Y, ⊤)) (M : Y.Modules) :
    (Scheme.Modules.pullback f).map (scalarMul r M) =
      scalarMul (f.appTop r) ((Scheme.Modules.pullback f).obj M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv M ((Scheme.Modules.pullback f).obj M)).injective
  have h1 : adj.homEquiv M ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).map (scalarMul r M)) =
      scalarMul r M ≫ adj.unit.app M := by
    rw [← Category.comp_id ((Scheme.Modules.pullback f).map (scalarMul r M)),
      Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    simp
  have h2 : adj.homEquiv M ((Scheme.Modules.pullback f).obj M)
      (scalarMul (f.appTop r) ((Scheme.Modules.pullback f).obj M)) =
      adj.unit.app M ≫ (Scheme.Modules.pushforward f).map
        (scalarMul (f.appTop r) ((Scheme.Modules.pullback f).obj M)) := by
    rw [Adjunction.homEquiv_unit]
  rw [h1, h2]
  ext U x
  let y : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) := (adj.unit.app M).app U x
  have hL : (scalarMul r M ≫ adj.unit.app M).app U x =
      (adj.unit.app M).app U (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r • x) := rfl
  have hR : (adj.unit.app M ≫ (Scheme.Modules.pushforward f).map
      (scalarMul (f.appTop r) ((Scheme.Modules.pullback f).obj M))).app U x =
      X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op (f.appTop r) • y := rfl
  rw [hL, hR, (adj.unit.app M).app_smul]
  have hsmul : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r •
      (adj.unit.app M).app U x =
      f.app U (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) • y := rfl
  have hnat : f.app U (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) =
      X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op (f.appTop r) := by
    have := ConcreteCategory.congr_hom (f.c.naturality (homOfLE (le_top : U ≤ ⊤)).op) r
    exact this
  rw [hsmul, hnat]

lemma scalarMul_comp_app_top_one {X : Scheme.{u}} (g : structureModule X ⟶ structureModule X)
    (r : Γ(X, ⊤)) :
    ((g ≫ scalarMul r (structureModule X)).app ⊤ (1 : Γ(X, ⊤)) : Γ(X, ⊤)) =
      (show Γ(X, ⊤) from g.app ⊤ (1 : Γ(X, ⊤))) * r := by
  let gx : Γ(X, ⊤) := g.app ⊤ (1 : Γ(X, ⊤))
  have h1 : (g ≫ scalarMul r (structureModule X)).app ⊤ (1 : Γ(X, ⊤)) =
      (scalarMul r (structureModule X)).app ⊤ gx := rfl
  have h2 : ((scalarMul r (structureModule X)).app ⊤ gx : Γ(X, ⊤)) =
      X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op r * gx := rfl
  rw [h1, h2]
  have hmap : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op r = r :=
    ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op (⊤ : X.Opens))) r
  rw [hmap]
  exact mul_comm r gx

lemma scalarMul_naturality {X : Scheme.{u}} (r : Γ(X, ⊤)) {M N : X.Modules} (f : M ⟶ N) :
    scalarMul r M ≫ f = f ≫ scalarMul r N := by
  ext U x
  have hL : (scalarMul r M ≫ f).app U x =
      f.app U (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r • x) := rfl
  have hR : (f ≫ scalarMul r N).app U x =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r • f.app U x := rfl
  rw [hL, hR]
  exact f.app_smul _ _

lemma isUnit_iso_app_top_one {X : Scheme.{u}} (g : structureModule X ≅ structureModule X) :
    @IsUnit (Γ(X, ⊤)) _ (g.hom.app ⊤ (1 : Γ(X, ⊤))) := by
  let u : Γ(X, ⊤) := g.hom.app ⊤ (1 : Γ(X, ⊤))
  let v : Γ(X, ⊤) := g.inv.app ⊤ (1 : Γ(X, ⊤))
  change IsUnit u
  rw [isUnit_iff_exists_inv]
  refine ⟨v, ?_⟩
  have hhom : g.hom = scalarMul u (structureModule X) :=
    eq_scalarMul_of_unitHom g.hom
  have h1 : ((g.inv ≫ g.hom).app ⊤ (1 : Γ(X, ⊤)) : Γ(X, ⊤)) = (1 : Γ(X, ⊤)) := by
    rw [g.inv_hom_id]
    rfl
  rw [hhom] at h1
  have h2 := scalarMul_comp_app_top_one g.inv u
  rw [h2] at h1
  change v * u = (1 : Γ(X, ⊤)) at h1
  rw [mul_comm]
  exact h1

-- 3. Restriction / Pullback natural isomorphism

noncomputable def restrictPullbackNatIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (hVU : V ≤ f ⁻¹ᵁ U) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor V.ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f.resLE U V hVU) :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f) (Scheme.Modules.restrictFunctorIsoPullback V.ι) ≪≫
    Scheme.Modules.pullbackComp V.ι f ≪≫
    Scheme.Modules.pullbackCongr (f.resLE_comp_ι hVU).symm ≪≫
    (Scheme.Modules.pullbackComp (f.resLE U V hVU) U.ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
      (Scheme.Modules.pullback (f.resLE U V hVU))

-- 4. IdealSheafData.comap on affine opens

lemma ker_includeLeftRingHom {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) :
    RingHom.ker (Algebra.TensorProduct.includeLeftRingHom :
      S →+* S ⊗[R] (R ⧸ I)) = I.map (algebraMap R S) := by
  let e₁ : S ⊗[R] (R ⧸ I) ≃ₐ[S]
      (S ⊗[R] R) ⧸ I.map (Algebra.TensorProduct.includeRight (A := S) (R := R)) :=
    Algebra.TensorProduct.tensorQuotientEquiv (R := R) S R S I
  let rid : S ⊗[R] R ≃ₐ[S] S := Algebra.TensorProduct.rid R S S
  have hmap : Ideal.map rid.toRingEquiv.toRingHom
      (I.map (Algebra.TensorProduct.includeRight (A := S) (R := R))) =
      I.map (algebraMap R S) := by
    erw [Ideal.map_map]
    congr 1
    ext x
    simp [rid, Algebra.smul_def]
  let e₂ : (S ⊗[R] R) ⧸ I.map (Algebra.TensorProduct.includeRight (A := S) (R := R)) ≃+*
      S ⧸ I.map (algebraMap R S) :=
    Ideal.quotientEquiv _ _ rid.toRingEquiv hmap.symm
  let e : S ⊗[R] (R ⧸ I) ≃+* S ⧸ I.map (algebraMap R S) := e₁.toRingEquiv.trans e₂
  have he : e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom =
      Ideal.Quotient.mk (I.map (algebraMap R S)) := by
    ext s
    change e₂ (e₁ (s ⊗ₜ[R] (Ideal.Quotient.mk I 1))) = _
    simp only [e₁, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
    change Ideal.Quotient.mk (I.map (algebraMap R S)) (rid (s ⊗ₜ[R] 1)) = _
    simp [rid, Algebra.smul_def]
  rw [← RingHom.ker_equiv_comp Algebra.TensorProduct.includeLeftRingHom e, he, Ideal.mk_ker]

lemma ideal_comap_top_of_isAffine {A B : Scheme.{u}} [IsAffine A] [IsAffine B]
    (g : A ⟶ B) (J : B.IdealSheafData) :
    (J.comap g).ideal ⟨⊤, isAffineOpen_top A⟩ =
      (J.ideal ⟨⊤, isAffineOpen_top B⟩).map g.appTop.hom := by
  let R : Type u := Γ(B, ⊤)
  let S : Type u := Γ(A, ⊤)
  let I : Ideal R := J.ideal ⟨⊤, isAffineOpen_top B⟩
  letI : Algebra R S := g.appTop.hom.toAlgebra
  have : IsAffine J.subscheme := isAffine_of_isAffineHom J.subschemeι
  have : IsOpenImmersion (J.subschemeCover.f ⟨⊤, isAffineOpen_top B⟩) :=
    J.subschemeCover.map_prop ⟨⊤, isAffineOpen_top B⟩
  have hQ : (J.subschemeCover.f ⟨⊤, isAffineOpen_top B⟩).opensRange = ⊤ := by
    rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]
    simp
  have hIsoJ : IsIso (J.subschemeCover.f ⟨⊤, isAffineOpen_top B⟩) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ hQ
  let eJ : J.glueDataObj ⟨⊤, isAffineOpen_top B⟩ ≅ J.subscheme :=
    @asIso _ _ _ _ (J.subschemeCover.f ⟨⊤, isAffineOpen_top B⟩) hIsoJ
  let eB : B ≅ Spec (.of R) := B.isoSpec
  let eA : A ≅ Spec (.of S) := A.isoSpec
  have hg : g ≫ eB.hom = eA.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    exact (Scheme.isoSpec_hom_naturality g).symm
  have hι0 : eJ.hom ≫ J.subschemeι ≫ eB.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))) := by
    change J.subschemeCover.f ⟨⊤, isAffineOpen_top B⟩ ≫ J.subschemeι ≫ B.isoSpec.hom = _
    have htop : (⊤ : B.Opens).ι ≫ B.isoSpec.hom =
        (isAffineOpen_top B).isoSpec.hom := by
      rw [IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_top]
      rfl
    have h2 : (isAffineOpen_top B).isoSpec.inv ≫ (⊤ : B.Opens).ι ≫ B.isoSpec.hom = 𝟙 _ := by
      rw [htop, (isAffineOpen_top B).isoSpec.inv_hom_id]
    rw [← Category.assoc, Scheme.IdealSheafData.subschemeCover_map_subschemeι,
      Scheme.IdealSheafData.glueDataObjι]
    exact (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _)))
  have hι : J.subschemeι ≫ eB.hom =
      eJ.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))) :=
    (Iso.eq_inv_comp eJ).mpr hι0
  have hg' : Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ eB.inv = eA.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc]
  have hι' : Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))) ≫ eB.inv =
      eJ.hom ≫ J.subschemeι :=
    (Iso.comp_inv_eq eB).mpr ((Category.assoc eJ.hom J.subschemeι eB.hom).trans hι0).symm
  let P := pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))
  let eP : pullback g J.subschemeι ≅ P :=
    { hom := pullback.map g J.subschemeι _ _ eA.hom eJ.inv eB.hom hg hι
      inv := pullback.map _ _ g J.subschemeι eA.inv eJ.hom eB.inv hg' hι'
      hom_inv_id := (pullback.map_comp eA.hom eA.inv eJ.inv eJ.hom eB.hom eB.inv hg hι hg' hι').trans
        (by ext1 <;> simp only [pullback.lift_fst, pullback.lift_snd,
          Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
      inv_hom_id := (pullback.map_comp eA.inv eA.hom eJ.hom eJ.inv eB.inv eB.hom hg' hι' hg hι).trans
        (by
          ext1
          · erw [pullback.lift_fst]; simp only [Iso.inv_hom_id, Category.comp_id]; exact (Category.id_comp _).symm
          · erw [pullback.lift_snd]; simp only [Iso.hom_inv_id, Category.comp_id]; exact (Category.id_comp _).symm) }
  let eSpec : P ≅ Spec (.of (S ⊗[R] (R ⧸ I))) := pullbackSpecIso R S (R ⧸ I)
  have hcomb : (eP ≪≫ eSpec).hom ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      pullback.fst g J.subschemeι ≫ eA.hom := by
    dsimp [eP, eSpec]
    rw [Category.assoc, pullbackSpecIso_hom_fst]
    exact pullback.lift_fst _ _ _
  have : QuasiCompact (pullback.fst g J.subschemeι) := inferInstance
  have hker_fst : (J.comap g).ideal ⟨⊤, isAffineOpen_top A⟩ =
      RingHom.ker (pullback.fst g J.subschemeι).appTop.hom := by
    rw [Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply]
    rfl
  rw [hker_fst]
  let f₁ := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
    S →+* S ⊗[R] (R ⧸ I)))
  have hfac : pullback.fst g J.subschemeι =
      (eP ≪≫ eSpec).hom ≫ f₁ ≫ eA.inv := by
    rw [← Category.assoc, hcomb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have happ : (pullback.fst g J.subschemeι).appTop =
      eA.inv.appTop ≫ f₁.appTop ≫ (eP ≪≫ eSpec).hom.appTop := by
    rw [hfac, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc]
  have heA : eA.inv.appTop = (Scheme.ΓSpecIso (.of S)).inv := by
    have hcomp : eA.hom.appTop ≫ eA.inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, eA.inv_hom_id, Scheme.Hom.id_appTop]
    have heAhom : eA.hom.appTop = (Scheme.ΓSpecIso (.of S)).hom := Scheme.toSpecΓ_appTop A
    rw [heAhom] at hcomp
    calc eA.inv.appTop
      _ = 𝟙 _ ≫ eA.inv.appTop := (Category.id_comp _).symm
      _ = ((Scheme.ΓSpecIso (.of S)).inv ≫ (Scheme.ΓSpecIso (.of S)).hom) ≫ eA.inv.appTop := by
          rw [Iso.inv_hom_id]
          rfl
      _ = (Scheme.ΓSpecIso (.of S)).inv ≫ (Scheme.ΓSpecIso (.of S)).hom ≫ eA.inv.appTop :=
          Category.assoc _ _ _
      _ = (Scheme.ΓSpecIso (.of S)).inv := by rw [hcomp, Category.comp_id]
  rw [happ, heA]
  have hnat : (Scheme.ΓSpecIso (.of S)).inv ≫ f₁.appTop =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        S →+* S ⊗[R] (R ⧸ I)) ≫ (Scheme.ΓSpecIso (.of (S ⊗[R] (R ⧸ I)))).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  have happ2 : ((Scheme.ΓSpecIso (.of S)).inv ≫ f₁.appTop ≫ (eP ≪≫ eSpec).hom.appTop).hom =
      (((eP ≪≫ eSpec).hom.appTop.hom).comp (Scheme.ΓSpecIso (.of (S ⊗[R] (R ⧸ I)))).inv.hom).comp
        (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] (R ⧸ I)) := by
    rw [← Category.assoc, hnat, Category.assoc]
    rfl
  rw [happ2]
  have : IsIso (eP ≪≫ eSpec).hom.appTop :=
    ⟨⟨(eP ≪≫ eSpec).inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
  let eq1 := (Scheme.ΓSpecIso (.of (S ⊗[R] (R ⧸ I)))).symm.commRingCatIsoToRingEquiv
  let eq2 := (asIso (eP ≪≫ eSpec).hom.appTop).commRingCatIsoToRingEquiv
  let eTot := eq1.trans eq2
  change RingHom.ker (eTot.toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] (R ⧸ I))) = _
  rw [RingHom.ker_equiv_comp _ eTot, ker_includeLeftRingHom]
  rfl

lemma ideal_comap_ι_top {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens) :
    have : IsAffine U.1.toScheme := U.2
    (J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩ =
      (J.ideal U).map U.1.topIso.inv.hom := by
  have : IsAffine U.1.toScheme := U.2
  let topU : U.1.toScheme.affineOpens := ⟨⊤, isAffineOpen_top U.1.toScheme⟩
  let imgU : X.affineOpens := ⟨U.1.ι ''ᵁ topU.1, topU.2.image_of_isOpenImmersion U.1.ι⟩
  have h1 : (J.comap U.1.ι).ideal topU = J.ideal imgU := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.1.ι topU]
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv, CommRingCat.hom_id, Ideal.comap_id]
    rfl
  have h2 : J.ideal imgU = (J.ideal U).map U.1.topIso.inv.hom := by
    have hle : imgU ≤ U := U.1.ι_image_top.le
    have hmap := (J.map_ideal hle).symm
    have heq : X.presheaf.map (homOfLE hle).op = U.1.topIso.inv := by
      dsimp [Scheme.Opens.topIso]
      exact congr_arg X.presheaf.map (congr_arg Quiver.Hom.op (Subsingleton.elim _ _))
    rw [← heq]
    exact hmap
  exact h1.trans h2

lemma ideal_comap_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.1 V.1 hVU).hom := by
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  let g := f.resLE U.1 V.1 hVU
  let topV : V.1.toScheme.affineOpens := ⟨⊤, isAffineOpen_top V.1.toScheme⟩
  have hVtop : (I.comap f).ideal V =
      (((I.comap f).comap V.1.ι).ideal topV).map V.1.topIso.hom.hom := by
    rw [ideal_comap_ι_top (I.comap f) V, Ideal.map_map]
    have hid : V.1.topIso.hom.hom.comp V.1.topIso.inv.hom = RingHom.id _ := by
      rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
    rw [hid, Ideal.map_id]
  have hUtop : (I.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩ =
      (I.ideal U).map U.1.topIso.inv.hom :=
    ideal_comap_ι_top I U
  have hcomp : (I.comap f).comap V.1.ι = (I.comap U.1.ι).comap g := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      f.resLE_comp_ι hVU]
  rw [hVtop, hcomp, ideal_comap_top_of_isAffine g (I.comap U.1.ι), hUtop]
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext x
  have happ : g.appTop = U.1.topIso.hom ≫ f.appLE U.1 V.1 hVU ≫ V.1.topIso.inv := by
    dsimp [g, Scheme.Hom.appTop]
    rw [f.resLE_app_top hVU]
  change V.1.topIso.hom.hom (g.appTop.hom (U.1.topIso.inv.hom x)) =
    (f.appLE U.1 V.1 hVU).hom x
  rw [happ]
  change V.1.topIso.hom (V.1.topIso.inv ((f.appLE U.1 V.1 hVU) (U.1.topIso.hom (U.1.topIso.inv x)))) =
    (f.appLE U.1 V.1 hVU) x
  have hUinv : U.1.topIso.hom (U.1.topIso.inv x) = x :=
    ConcreteCategory.congr_hom U.1.topIso.inv_hom_id x
  have hVinv : ∀ y, V.1.topIso.hom (V.1.topIso.inv y) = y :=
    fun y ↦ ConcreteCategory.congr_hom V.1.topIso.inv_hom_id y
  rw [hUinv, hVinv]

-- 5. Non-zero-divisors via blow-up isomorphism over X \ Z

lemma isCartier_top (W : Scheme.{u}) : IsCartier (⊤ : W.IdealSheafData) := by
  intro w
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  refine ⟨⟨U, hU⟩, 1, hwU, Submonoid.one_mem _, ?_⟩
  simp

lemma idealSheaf_eq_top_of_support_eq_bot {W : Scheme.{u}} (I : W.IdealSheafData)
    (hI : (I.support : Set W) = ∅) : I = ⊤ := by
  apply Scheme.IdealSheafData.ext
  ext1 U
  change I.ideal U = ⊤
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top]
  have h1 : (I.support : Set W) ∩ U.1 = ∅ := by simp [hI]
  rw [I.coe_support_inter U] at h1
  have h2 := congr_arg (U.2.fromSpec ⁻¹' ·) h1
  simp only [Set.preimage_empty] at h2
  rw [Set.preimage_inter] at h2
  have hsub : U.2.fromSpec ⁻¹' (U.1 : Set W) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact U.2.range_fromSpec ▸ Set.mem_range_self x
  rw [hsub, Set.inter_univ] at h2
  rw [← IsAffineOpen.fromSpec_preimage_zeroLocus U.2]
  exact h2

lemma isIso_morphismRestrict_compl {X Y : Scheme.{u}} (Z : X.IdealSheafData)
    (φ : Y ⟶ X) (hφ : IsBlowup Z φ) :
    let U₀ : X.Opens := ⟨(Z.support : Set X)ᶜ, Z.support.isClosed.isOpen_compl⟩
    IsIso (φ ∣_ U₀) := by
  intro U₀
  have hZ_U₀ : Z.comap U₀.ι = ⊤ := by
    apply idealSheaf_eq_top_of_support_eq_bot
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false]
    exact x.2
  have hZ_φU₀ : Z.comap ((φ ⁻¹ᵁ U₀).ι ≫ φ) = ⊤ := by
    apply idealSheaf_eq_top_of_support_eq_bot
    rw [Scheme.IdealSheafData.support_comap]
    ext y
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false]
    exact y.2
  obtain ⟨s, hs, -⟩ := hφ.2 U₀.toScheme U₀.ι (hZ_U₀ ▸ isCartier_top U₀.toScheme)
  have hrange : Set.range s ⊆ (φ ⁻¹ᵁ U₀ : Set Y) := by
    rintro _ ⟨x, rfl⟩
    change φ.base (s.base x) ∈ U₀
    have hx : φ.base (s.base x) = U₀.ι.base x := congr_arg (fun f ↦ f.base x) hs
    rw [hx]
    exact x.2
  let s' : U₀.toScheme ⟶ (φ ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (φ ⁻¹ᵁ U₀).ι s (by simpa using hrange)
  have hs' : s' ≫ (φ ⁻¹ᵁ U₀).ι = s := IsOpenImmersion.lift_fac _ _ _
  have hleft : s' ≫ (φ ∣_ U₀) = 𝟙 U₀.toScheme := by
    rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, hs', hs, Category.id_comp]
  have huniq : (φ ∣_ U₀) ≫ s = (φ ⁻¹ᵁ U₀).ι := by
    have h1 : ((φ ∣_ U₀) ≫ s) ≫ φ = (φ ⁻¹ᵁ U₀).ι ≫ φ := by
      rw [Category.assoc, hs, morphismRestrict_ι]
    obtain ⟨_, _, huniq⟩ := hφ.2 (φ ⁻¹ᵁ U₀).toScheme ((φ ⁻¹ᵁ U₀).ι ≫ φ)
      (hZ_φU₀ ▸ isCartier_top _)
    exact (huniq ((φ ∣_ U₀) ≫ s) h1).trans (huniq (φ ⁻¹ᵁ U₀).ι rfl).symm
  have hright : (φ ∣_ U₀) ≫ s' = 𝟙 (φ ⁻¹ᵁ U₀).toScheme := by
    rw [← cancel_mono (φ ⁻¹ᵁ U₀).ι, Category.assoc, hs', huniq, Category.id_comp]
  exact ⟨⟨s', hright, hleft⟩⟩

lemma appLE_r_mem_nonZeroDivisors {X Y : Scheme.{u}} [IsIntegral X]
    (Z : X.IdealSheafData) (φ : Y ⟶ X) (hφ : IsBlowup Z φ)
    (y : Y) (U : X.Opens) (hU : IsAffineOpen U) (hxy : φ.base y ∈ U)
    (r : Γ(U.toScheme, ⊤)) (hr : r ∈ nonZeroDivisors Γ(U.toScheme, ⊤)) :
    ∃ (V : Y.affineOpens) (hVU : V.1 ≤ φ ⁻¹ᵁ U),
      y ∈ V.1 ∧
      V.1.topIso.inv (φ.appLE U V.1 hVU (U.topIso.hom r)) ∈ nonZeroDivisors Γ(V.1.toScheme, ⊤) := by
  obtain ⟨W, t₀, hyW, ht₀, hZ_W⟩ := hφ.1 y
  have hy_inter : y ∈ φ ⁻¹ᵁ U := hxy
  obtain ⟨f, hf_le, hyf⟩ := W.2.exists_basicOpen_le ⟨y, hy_inter⟩ hyW
  let V : Y.affineOpens := Y.affineBasicOpen f
  have hVW : V.1 ≤ W.1 := Y.basicOpen_le f
  have hVU : V.1 ≤ φ ⁻¹ᵁ U := hf_le
  refine ⟨V, hVU, hyf, ?_⟩
  let t : Γ(Y, V.1) := Y.presheaf.map (homOfLE hVW).op t₀
  have hZ_V : (Z.comap φ).ideal V = Ideal.span {t} := by
    have := (Z.comap φ).map_ideal_basicOpen W f
    rw [hZ_W, Ideal.map_span, Set.image_singleton] at this
    exact this.symm
  let : Algebra Γ(Y, W.1) Γ(Y, V.1) := (Y.presheaf.map (homOfLE hVW).op).hom.toAlgebra
  have : IsLocalization.Away f Γ(Y, V.1) := W.2.isLocalization_basicOpen f
  have ht_nzd : t ∈ nonZeroDivisors Γ(Y, V.1) := by
    exact IsLocalization.map_nonZeroDivisors_le (.powers f) Γ(Y, V.1)
      (Submonoid.mem_map_of_mem _ ht₀)
  let Vt : Y.affineOpens := Y.affineBasicOpen t
  have hVtV : Vt.1 ≤ V.1 := Y.basicOpen_le t
  let : Algebra Γ(Y, V.1) Γ(Y, Vt.1) := (Y.presheaf.map (homOfLE hVtV).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(Y, Vt.1) := V.2.isLocalization_basicOpen t
  have hVt_inj : Function.Injective (Y.presheaf.map (homOfLE hVtV).op).hom := by
    change Function.Injective (algebraMap Γ(Y, V.1) Γ(Y, Vt.1))
    apply IsLocalization.injective (M := Submonoid.powers t) Γ(Y, Vt.1)
    intro a ha
    rw [Submonoid.mem_powers_iff] at ha
    obtain ⟨n, rfl⟩ := ha
    exact pow_mem ht_nzd n
  have : Nonempty V.1 := ⟨⟨y, hyf⟩⟩
  have : Nontrivial Γ(Y, V.1) := ⟨⟨1, 0, fun h10 ↦ by
    let p : PrimeSpectrum Γ(Y, V.1) :=
      (V.1.toScheme.isoSpec.hom.base ⟨y, hyf⟩ : PrimeSpectrum Γ(V.1.toScheme, ⊤)).comap
        V.1.topIso.inv.hom
    have h1 : (1 : Γ(Y, V.1)) ∈ p.asIdeal := h10 ▸ p.asIdeal.zero_mem
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩⟩
  have : Nontrivial Γ(Y, Vt.1) := ⟨⟨1, 0, fun h10 ↦ one_ne_zero (hVt_inj (by simpa using h10))⟩⟩
  have : Nonempty Vt.1 := by
    have : Nonempty (Spec Γ(Y, Vt.1)) := inferInstance
    exact Nonempty.map Vt.2.isoSpec.inv inferInstance
  let U₀ : X.Opens := ⟨(Z.support : Set X)ᶜ, Z.support.isClosed.isOpen_compl⟩
  have hVt_U₀ : Vt.1 ≤ φ ⁻¹ᵁ U₀ := by
    intro z hz
    change φ.base z ∉ (Z.support : Set X)
    have hz_supp : z ∉ ((Z.comap φ).support : Set Y) := by
      have hzV : z ∈ V.1 := hVtV hz
      change ¬ (z ∈ (Z.comap φ).support)
      rw [(Z.comap φ).mem_support_iff_of_mem hzV, hZ_V,
        Y.zeroLocus_span, Scheme.mem_zeroLocus_iff]
      push Not
      exact ⟨t, rfl, hz⟩
    simpa [Scheme.IdealSheafData.support_comap] using hz_supp
  have : IsIso (φ ∣_ U₀) := isIso_morphismRestrict_compl Z φ hφ
  let k : Vt.1.toScheme ⟶ X := Y.homOfLE hVt_U₀ ≫ (φ ∣_ U₀) ≫ U₀.ι
  have hk_eq : k = Vt.1.ι ≫ φ :=
    (congrArg (Y.homOfLE hVt_U₀ ≫ ·) (morphismRestrict_ι φ U₀)).trans
      (Y.homOfLE_ι_assoc hVt_U₀ φ)
  have : IsOpenImmersion k := inferInstance
  let W_X : X.Opens := k.opensRange
  have : Nonempty W_X := by
    have hne : Nonempty Vt.1 := inferInstance
    obtain ⟨z⟩ := hne
    exact ⟨⟨k.base z, ⟨z, rfl⟩⟩⟩
  have : IsIntegral W_X.toScheme := isIntegral_of_isOpenImmersion W_X.ι
  have : IsIntegral Vt.1.toScheme := isIntegral_of_isOpenImmersion k
  have : IsDomain Γ(Y, Vt.1) :=
    (Vt.1.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv).isDomain Γ(Vt.1.toScheme, ⊤)
  have : IsDomain Γ(Y, V.1) := hVt_inj.isDomain _
  have hW_X_U : W_X ≤ U := by
    rintro _ ⟨z, rfl⟩
    have : z.1 ∈ φ ⁻¹ᵁ U := hVU (hVtV z.2)
    change k.base z ∈ U
    rw [hk_eq]
    exact this
  have hr_ne : U.topIso.hom r ≠ 0 := by
    have : Nonempty U := ⟨⟨φ.base y, hxy⟩⟩
    have : IsAffine U.toScheme := hU
    have : Nontrivial Γ(U.toScheme, ⊤) := ⟨⟨1, 0, fun h10 ↦ by
      let p : PrimeSpectrum Γ(U.toScheme, ⊤) := U.toScheme.isoSpec.hom.base ⟨φ.base y, hxy⟩
      have h1 : (1 : Γ(U.toScheme, ⊤)) ∈ p.asIdeal := h10 ▸ p.asIdeal.zero_mem
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    intro h
    have h' : U.topIso.hom r = U.topIso.hom 0 := by rw [h, map_zero]
    exact hr0 (U.topIso.commRingCatIsoToRingEquiv.injective h')
  have hr_res_ne : (X.presheaf.map (homOfLE hW_X_U).op) (U.topIso.hom r) ≠ 0 := by
    intro h0
    exact hr_ne (map_injective_of_isIntegral X (homOfLE hW_X_U) (by simpa using h0))
  let r' : Γ(Y, V.1) := φ.appLE U V.1 hVU (U.topIso.hom r)
  have hr'_ne : r' ≠ 0 := by
    intro h0
    have h1 : (Y.presheaf.map (homOfLE hVtV).op) r' = 0 := by simp [h0]
    have hres_eq : φ.resLE U Vt.1 (hVtV.trans hVU) = k.isoOpensRange.hom ≫ X.homOfLE hW_X_U := by
      rw [← cancel_mono U.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.isoOpensRange_hom_ι, hk_eq]
    have happ_eq := congr_arg (fun m : Vt.1.toScheme ⟶ U.toScheme ↦ m.appTop) hres_eq
    have hL : (φ.resLE U Vt.1 (hVtV.trans hVU)).appTop =
        U.topIso.hom ≫ φ.appLE U Vt.1 (hVtV.trans hVU) ≫ Vt.1.topIso.inv := by
      simp [Scheme.Hom.appTop, φ.resLE_app_top]
    have hR : (k.isoOpensRange.hom ≫ X.homOfLE hW_X_U).appTop =
        (X.homOfLE hW_X_U).appTop ≫ k.isoOpensRange.hom.appTop :=
      Scheme.Hom.comp_appTop _ _
    have hX_app : (X.homOfLE hW_X_U).appTop =
        U.topIso.hom ≫ X.presheaf.map (homOfLE hW_X_U).op ≫ W_X.topIso.inv := by
      dsimp [Scheme.Hom.appTop, Scheme.Opens.topIso]
      simp only [Scheme.homOfLE_app]
      change X.presheaf.map (homOfLE _).op =
        X.presheaf.map (eqToIso _).hom.op ≫ X.presheaf.map (homOfLE hW_X_U).op ≫
          X.presheaf.map (eqToIso _).inv.op
      rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
      rfl
    have hVt_zero : (φ.resLE U Vt.1 (hVtV.trans hVU)).appTop r = 0 := by
      rw [hL]
      change Vt.1.topIso.inv ((φ.appLE U Vt.1 (hVtV.trans hVU)) (U.topIso.hom r)) = 0
      have hfac_app : φ.appLE U Vt.1 (hVtV.trans hVU) =
          φ.appLE U V.1 hVU ≫ Y.presheaf.map (homOfLE hVtV).op := by
        dsimp [Scheme.Hom.appLE]
        rw [Category.assoc, ← Y.presheaf.map_comp]
        rfl
      rw [hfac_app]
      change Vt.1.topIso.inv ((Y.presheaf.map (homOfLE hVtV).op) r') = 0
      rw [h1, map_zero]
    rw [happ_eq, hR] at hVt_zero
    have : IsIso k.isoOpensRange.hom.appTop :=
      ⟨⟨k.isoOpensRange.inv.appTop,
        by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
    have hinj_k : Function.Injective k.isoOpensRange.hom.appTop :=
      (ConcreteCategory.bijective_of_isIso _).1
    change k.isoOpensRange.hom.appTop (((X.homOfLE hW_X_U).appTop) r) = 0 at hVt_zero
    have hW_zero : ((X.homOfLE hW_X_U).appTop) r = 0 := hinj_k (by rw [hVt_zero, map_zero])
    rw [hX_app] at hW_zero
    have hres_zero : (X.presheaf.map (homOfLE hW_X_U).op) (U.topIso.hom r) = 0 := by
      have hw : W_X.topIso.inv ((X.presheaf.map (homOfLE hW_X_U).op) (U.topIso.hom r)) =
          W_X.topIso.inv 0 := by
        rw [map_zero]
        exact hW_zero
      exact W_X.topIso.symm.commRingCatIsoToRingEquiv.injective hw
    exact hr_res_ne hres_zero
  have : IsDomain Γ(V.1.toScheme, ⊤) :=
    V.1.topIso.commRingCatIsoToRingEquiv.toMulEquiv.isDomain Γ(Y, V.1)
  refine mem_nonZeroDivisors_of_ne_zero fun h ↦ ?_
  have h' : V.1.topIso.inv r' = V.1.topIso.inv 0 := by
    rw [map_zero]
    exact h
  exact hr'_ne (V.1.topIso.symm.commRingCatIsoToRingEquiv.injective h')

end OMA.P_mo_125519

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_125519.main := by
  intro k _ _ X _ p _ _ D Z _ _ _ I _ C _ _ Y φ hφ L
  let Mbundle : Y.Modules := (Scheme.Modules.pullback φ).obj L.bundle
  let Msec : structureModule Y ⟶ Mbundle :=
    (OMA.P_mo_125519.pullbackUnitIso φ).inv ≫ (Scheme.Modules.pullback φ).map L.sectionMap
  refine ⟨⟨Mbundle, Msec, ?_⟩, ⟨Iso.refl _⟩⟩
  intro y
  obtain ⟨U, hU, e, hxy, hr_nzd, hD_U⟩ := L.localEquation (φ.base y)
  let r : Γ(U.toScheme, ⊤) := sectionEquation L.sectionMap U e
  change r ∈ nonZeroDivisors Γ(U.toScheme, ⊤) at hr_nzd
  change D.ideal ⟨U, hU⟩ = Ideal.span {U.topIso.hom r} at hD_U
  obtain ⟨V, hVU, hyV, hr'_nzd⟩ :=
    OMA.P_mo_125519.appLE_r_mem_nonZeroDivisors Z φ hφ y U hU hxy r hr_nzd
  let g := φ.resLE U V.1 hVU
  let η := OMA.P_mo_125519.restrictPullbackNatIso φ U V.1 hVU
  let e' : Mbundle.restrict V.1.ι ≅ structureModule V.1.toScheme :=
    η.app L.bundle ≪≫
      (Scheme.Modules.pullback g).mapIso e ≪≫
      OMA.P_mo_125519.pullbackUnitIso g
  refine ⟨V.1, V.2, e', hyV, ?_⟩
  let sU : structureModule U.toScheme ⟶ structureModule U.toScheme :=
    (Scheme.Modules.restrictUnitIso U.ι).inv ≫
      (Scheme.Modules.restrictFunctor U.ι).map L.sectionMap ≫ e.hom
  have hsU : sU = OMA.P_mo_125519.scalarMul r (structureModule U.toScheme) :=
    OMA.P_mo_125519.eq_scalarMul_of_unitHom sU
  have hsU_rest : (Scheme.Modules.restrictFunctor U.ι).map L.sectionMap =
      (Scheme.Modules.restrictUnitIso U.ι).hom ≫
        OMA.P_mo_125519.scalarMul r (structureModule U.toScheme) ≫ e.inv := by
    have h1a : (Scheme.Modules.restrictUnitIso U.ι).hom ≫ sU =
        (Scheme.Modules.restrictFunctor U.ι).map L.sectionMap ≫ e.hom :=
      (Scheme.Modules.restrictUnitIso U.ι).hom_inv_id_assoc _
    have h1 : (Scheme.Modules.restrictUnitIso U.ι).hom ≫ sU ≫ e.inv =
        (Scheme.Modules.restrictFunctor U.ι).map L.sectionMap :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) h1a)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e.hom_inv_id).trans (Category.comp_id _)))
    rw [← h1, hsU]
  have hnat_sec :
      (Scheme.Modules.restrictFunctor V.1.ι).map ((Scheme.Modules.pullback φ).map L.sectionMap) ≫
        η.hom.app L.bundle =
      η.hom.app (structureModule X) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.restrictFunctor U.ι).map L.sectionMap) :=
    η.hom.naturality L.sectionMap
  let β : structureModule V.1.toScheme ≅ structureModule V.1.toScheme :=
    (Scheme.Modules.restrictUnitIso V.1.ι).symm ≪≫
      (Scheme.Modules.restrictFunctor V.1.ι).mapIso (OMA.P_mo_125519.pullbackUnitIso φ).symm ≪≫
      η.app (structureModule X) ≪≫
      (Scheme.Modules.pullback g).mapIso (Scheme.Modules.restrictUnitIso U.ι) ≪≫
      OMA.P_mo_125519.pullbackUnitIso g
  let sV : structureModule V.1.toScheme ⟶ structureModule V.1.toScheme :=
    (Scheme.Modules.restrictUnitIso V.1.ι).inv ≫
      (Scheme.Modules.restrictFunctor V.1.ι).map Msec ≫ e'.hom
  have hsV : sV = β.hom ≫ OMA.P_mo_125519.scalarMul (g.appTop r) (structureModule V.1.toScheme) := by
    have hconj :
        OMA.P_mo_125519.scalarMul (g.appTop r) ((Scheme.Modules.pullback g).obj (structureModule U.toScheme)) ≫
          (Scheme.Modules.pullback g).map e.inv ≫
          (Scheme.Modules.pullback g).map e.hom ≫
          (OMA.P_mo_125519.pullbackUnitIso g).hom =
        (OMA.P_mo_125519.pullbackUnitIso g).hom ≫
          OMA.P_mo_125519.scalarMul (g.appTop r) (structureModule V.1.toScheme) := by
      have hid : (Scheme.Modules.pullback g).map e.inv ≫ (Scheme.Modules.pullback g).map e.hom = 𝟙 _ :=
        ((Scheme.Modules.pullback g).mapIso e).inv_hom_id
      rw [← Category.assoc ((Scheme.Modules.pullback g).map e.inv), hid, Category.id_comp]
      exact OMA.P_mo_125519.scalarMul_naturality (g.appTop r) (OMA.P_mo_125519.pullbackUnitIso g).hom
    have hm1 : (Scheme.Modules.restrictFunctor V.1.ι).map Msec =
        (Scheme.Modules.restrictFunctor V.1.ι).map (OMA.P_mo_125519.pullbackUnitIso φ).inv ≫
          (Scheme.Modules.restrictFunctor V.1.ι).map ((Scheme.Modules.pullback φ).map L.sectionMap) :=
      Functor.map_comp _ _ _
    have hm2 : (Scheme.Modules.pullback g).map
        ((Scheme.Modules.restrictUnitIso U.ι).hom ≫
          OMA.P_mo_125519.scalarMul r (structureModule U.toScheme) ≫ e.inv) =
        (Scheme.Modules.pullback g).map (Scheme.Modules.restrictUnitIso U.ι).hom ≫
          (Scheme.Modules.pullback g).map (OMA.P_mo_125519.scalarMul r (structureModule U.toScheme)) ≫
            (Scheme.Modules.pullback g).map e.inv :=
      (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
    have he'_hom : e'.hom = η.hom.app L.bundle ≫ (Scheme.Modules.pullback g).map e.hom ≫
        (OMA.P_mo_125519.pullbackUnitIso g).hom := rfl
    have hβ_hom : β.hom = (Scheme.Modules.restrictUnitIso V.1.ι).inv ≫
        (Scheme.Modules.restrictFunctor V.1.ι).map (OMA.P_mo_125519.pullbackUnitIso φ).inv ≫
        η.hom.app (structureModule X) ≫
        (Scheme.Modules.pullback g).map (Scheme.Modules.restrictUnitIso U.ι).hom ≫
        (OMA.P_mo_125519.pullbackUnitIso g).hom := rfl
    let F := Scheme.Modules.restrictFunctor V.1.ι
    let G := Scheme.Modules.pullback g
    let uV := (Scheme.Modules.restrictUnitIso V.1.ι).inv
    let uφ := (OMA.P_mo_125519.pullbackUnitIso φ).inv
    let uU := (Scheme.Modules.restrictUnitIso U.ι).hom
    let ug := (OMA.P_mo_125519.pullbackUnitIso g).hom
    let scU := OMA.P_mo_125519.scalarMul r (structureModule U.toScheme)
    let scV := OMA.P_mo_125519.scalarMul (g.appTop r) (structureModule V.1.toScheme)
    have hstep1 : F.map Msec ≫ e'.hom =
        F.map uφ ≫ (F.map ((Scheme.Modules.pullback φ).map L.sectionMap) ≫ η.hom.app L.bundle) ≫
          G.map e.hom ≫ ug := by
      calc F.map Msec ≫ e'.hom
        _ = (F.map uφ ≫ F.map ((Scheme.Modules.pullback φ).map L.sectionMap)) ≫
              (η.hom.app L.bundle ≫ G.map e.hom ≫ ug) := congrArg₂ (· ≫ ·) hm1 he'_hom
        _ = F.map uφ ≫ (F.map ((Scheme.Modules.pullback φ).map L.sectionMap) ≫
              (η.hom.app L.bundle ≫ G.map e.hom ≫ ug)) := Category.assoc _ _ _
        _ = F.map uφ ≫ ((F.map ((Scheme.Modules.pullback φ).map L.sectionMap) ≫
              η.hom.app L.bundle) ≫ G.map e.hom ≫ ug) :=
            congrArg (F.map uφ ≫ ·) (Category.assoc _ _ _).symm
    have hstep2 : F.map ((Scheme.Modules.pullback φ).map L.sectionMap) ≫ η.hom.app L.bundle =
        η.hom.app (structureModule X) ≫ G.map uU ≫ G.map scU ≫ G.map e.inv := by
      refine hnat_sec.trans (congrArg (η.hom.app (structureModule X) ≫ ·) ?_)
      exact (congrArg G.map hsU_rest).trans hm2
    have hstep3 : (η.hom.app (structureModule X) ≫ G.map uU ≫ G.map scU ≫ G.map e.inv) ≫
          G.map e.hom ≫ ug =
        η.hom.app (structureModule X) ≫ G.map uU ≫ ug ≫ scV := by
      calc (η.hom.app (structureModule X) ≫ G.map uU ≫ G.map scU ≫ G.map e.inv) ≫
            G.map e.hom ≫ ug
        _ = η.hom.app (structureModule X) ≫
              ((G.map uU ≫ G.map scU ≫ G.map e.inv) ≫ G.map e.hom ≫ ug) := Category.assoc _ _ _
        _ = η.hom.app (structureModule X) ≫
              (G.map uU ≫ ((G.map scU ≫ G.map e.inv) ≫ G.map e.hom ≫ ug)) :=
            congrArg (η.hom.app (structureModule X) ≫ ·) (Category.assoc _ _ _)
        _ = η.hom.app (structureModule X) ≫
              (G.map uU ≫ (G.map scU ≫ G.map e.inv ≫ G.map e.hom ≫ ug)) :=
            congrArg (fun m ↦ η.hom.app (structureModule X) ≫ G.map uU ≫ m) (Category.assoc _ _ _)
        _ = η.hom.app (structureModule X) ≫ (G.map uU ≫ (ug ≫ scV)) := by
            have hsc := congrArg (· ≫ G.map e.inv ≫ G.map e.hom ≫ ug)
              (OMA.P_mo_125519.pullback_map_scalarMul g r (structureModule U.toScheme))
            exact congrArg (fun m ↦ η.hom.app (structureModule X) ≫ G.map uU ≫ m) (hsc.trans hconj)
    have hassoc : uV ≫ F.map uφ ≫ η.hom.app (structureModule X) ≫ G.map uU ≫ ug ≫ scV =
        (uV ≫ F.map uφ ≫ η.hom.app (structureModule X) ≫ G.map uU ≫ ug) ≫ scV := by
      calc uV ≫ F.map uφ ≫ η.hom.app (structureModule X) ≫ G.map uU ≫ ug ≫ scV
        _ = uV ≫ F.map uφ ≫ η.hom.app (structureModule X) ≫ (G.map uU ≫ ug) ≫ scV :=
            congrArg (fun m ↦ uV ≫ F.map uφ ≫ η.hom.app (structureModule X) ≫ m)
              (Category.assoc _ _ _).symm
        _ = uV ≫ F.map uφ ≫ (η.hom.app (structureModule X) ≫ G.map uU ≫ ug) ≫ scV :=
            congrArg (fun m ↦ uV ≫ F.map uφ ≫ m) (Category.assoc _ _ _).symm
        _ = uV ≫ (F.map uφ ≫ η.hom.app (structureModule X) ≫ G.map uU ≫ ug) ≫ scV :=
            congrArg (uV ≫ ·) (Category.assoc _ _ _).symm
        _ = (uV ≫ F.map uφ ≫ η.hom.app (structureModule X) ≫ G.map uU ≫ ug) ≫ scV :=
            (Category.assoc _ _ _).symm
    have h14 : sV = uV ≫ F.map uφ ≫ (η.hom.app (structureModule X) ≫ G.map uU ≫ ug ≫ scV) :=
      congrArg (uV ≫ ·) (hstep1.trans
        (congrArg (F.map uφ ≫ ·) ((congrArg (· ≫ G.map e.hom ≫ ug) hstep2).trans hstep3)))
    exact (h14.trans hassoc).trans (congrArg (· ≫ scV) hβ_hom.symm)
  let u : Γ(V.1.toScheme, ⊤) := β.hom.app ⊤ (1 : Γ(V.1.toScheme, ⊤))
  have hu : IsUnit u := OMA.P_mo_125519.isUnit_iso_app_top_one β
  have hr_eq : sectionEquation Msec V.1 e' = u * g.appTop r :=
    (congrArg (fun m : structureModule V.1.toScheme ⟶ structureModule V.1.toScheme ↦
      (m.app ⊤) (1 : Γ(V.1.toScheme, ⊤))) hsV).trans
      (OMA.P_mo_125519.scalarMul_comp_app_top_one β.hom (g.appTop r))
  have hg_app : g.appTop r = V.1.topIso.inv (φ.appLE U V.1 hVU (U.topIso.hom r)) := by
    dsimp [g, Scheme.Hom.appTop]
    simp [φ.resLE_app_top hVU]
    rfl
  rw [hr_eq, hg_app]
  refine ⟨mul_mem hu.mem_nonZeroDivisors hr'_nzd, ?_⟩
  rw [OMA.P_mo_125519.ideal_comap_of_le φ D ⟨U, hU⟩ V hVU, hD_U, Ideal.map_span,
    Set.image_singleton]
  have huV : IsUnit (V.1.topIso.hom u) := hu.map V.1.topIso.hom.hom
  have hinv_hom : ∀ x : Γ(Y, V.1), V.1.topIso.hom (V.1.topIso.inv x) = x :=
    fun x ↦ ConcreteCategory.congr_hom V.1.topIso.inv_hom_id x
  rw [map_mul, hinv_hom]
  exact (Ideal.span_singleton_mul_left_unit huV _).symm