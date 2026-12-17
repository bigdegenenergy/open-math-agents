import OMAStatements.S_mo_286086

open OMA.S_mo_286086

namespace OMA.P_mo_286086

open CategoryTheory Category Limits ZeroObject Pretriangulated DerivedCategory

noncomputable section

abbrev PFin : ObjectProperty AddCommGrpCat.{0} := AddCommGrpCat.isFinite.{0}

instance : PFin.IsClosedUnderBinaryProducts := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let A := F.obj ⟨WalkingPair.left⟩
  let B := F.obj ⟨WalkingPair.right⟩
  have hA : Finite A := hF ⟨WalkingPair.left⟩
  have hB : Finite B := hF ⟨WalkingPair.right⟩
  let e₁ : limit F ≅ A ⨯ B :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit F)
      ((IsLimit.equivOfNatIsoOfIso (Discrete.natIso fun j => by rcases j with ⟨_ | _⟩ <;> rfl)
        _ _ (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp))).1 (limit.isLimit (pair A B)))
  let e₂ : A ⨯ B ≅ AddCommGrpCat.of (A × B) :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit (pair A B))
      (AddCommGrpCat.binaryProductLimitCone A B).isLimit
  exact PFin.prop_of_iso (e₁ ≪≫ e₂).symm (inferInstanceAs (Finite (A × B)))

instance : PFin.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance : Abelian PFin.FullSubcategory := inferInstance

def FinCarrier (n : ℕ) : Type 0 := Fin n

lemma essentiallySmall_PFin : EssentiallySmall.{0} PFin.FullSubcategory := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let S := Σ n : ℕ, AddCommGroup (FinCarrier n)
  let mkObj : S → Skeleton PFin.FullSubcategory := fun ⟨n, g⟩ =>
    toSkeleton (⟨@AddCommGrpCat.of (FinCarrier n) g,
      show Finite (FinCarrier n) from inferInstanceAs (Finite (Fin n))⟩ : PFin.FullSubcategory)
  refine small_of_surjective (f := mkObj) ?_
  intro x
  obtain ⟨X, hX⟩ := Quotient.exists_rep (x : Quotient (isIsomorphicSetoid PFin.FullSubcategory))
  haveI : Finite X.obj := X.property
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.obj
  let e' : X.obj ≃ FinCarrier n := e
  let g : AddCommGroup (FinCarrier n) := Equiv.addCommGroup e'.symm
  let eqv : X.obj ≃+ (@AddCommGrpCat.of (FinCarrier n) g) :=
    { toEquiv := e'
      map_add' := fun a b => by
        change e' (a + b) = e' (e'.symm (e' a) + e'.symm (e' b))
        simp }
  let Y : PFin.FullSubcategory :=
    ⟨@AddCommGrpCat.of (FinCarrier n) g,
      show Finite (FinCarrier n) from inferInstanceAs (Finite (Fin n))⟩
  let iso : X ≅ Y := PFin.isoMk (AddEquiv.toAddCommGrpIso eqv)
  have hXY : mkObj ⟨n, g⟩ = toSkeleton X := Quotient.sound ⟨iso.symm⟩
  exact ⟨⟨n, g⟩, hXY.trans hX⟩

instance : EssentiallySmall.{0} PFin.FullSubcategory := essentiallySmall_PFin

def Z2hom : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 4) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => if x = 0 then 0 else 2
      map_zero' := by decide
      map_add' := by decide }

def Z4hom : AddCommGrpCat.of (ZMod 4) ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

lemma fg_zero_hom : Z2hom ≫ Z4hom = 0 := by
  ext (x : ZMod 2)
  fin_cases x <;> decide

lemma gf_eq_two_hom : Z4hom ≫ Z2hom = 2 • 𝟙 (AddCommGrpCat.of (ZMod 4)) := by
  ext (x : ZMod 4)
  fin_cases x <;> decide

lemma g42_ne_zero_hom : Z4hom ≠ 0 := by
  intro h
  have h1 : Z4hom.hom (1 : ZMod 4) = (0 : AddCommGrpCat.of (ZMod 4) ⟶ AddCommGrpCat.of (ZMod 2)).hom 1 :=
    congr_arg (fun t => t.hom 1) h
  revert h1
  decide

lemma mono_Z2hom : Mono Z2hom := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro (x : ZMod 2) (y : ZMod 2) h
  fin_cases x <;> fin_cases y <;> simp [Z2hom] at h <;> first | rfl | exact absurd h (by decide)

lemma epi_Z4hom : Epi Z4hom := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro (y : ZMod 2)
  fin_cases y
  · exact ⟨(0 : ZMod 4), by simp [Z4hom]; rfl⟩
  · exact ⟨(1 : ZMod 4), by simp [Z4hom]; rfl⟩

def Z2 : PFin.FullSubcategory := ⟨AddCommGrpCat.of (ZMod 2), inferInstanceAs (Finite (ZMod 2))⟩

def Z4 : PFin.FullSubcategory := ⟨AddCommGrpCat.of (ZMod 4), inferInstanceAs (Finite (ZMod 4))⟩

def f24 : Z2 ⟶ Z4 := PFin.homMk Z2hom

def g42 : Z4 ⟶ Z2 := PFin.homMk Z4hom

lemma fg_zero : f24 ≫ g42 = 0 := PFin.ι.map_injective fg_zero_hom

lemma gf_eq_two : g42 ≫ f24 = 2 • 𝟙 Z4 := by
  apply PFin.ι.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id]
  exact gf_eq_two_hom

lemma g42_ne_zero : g42 ≠ 0 := fun h => g42_ne_zero_hom (congr_arg PFin.ι.map h)

lemma two_smul_eq_zero_imp_comp_g42 {A : PFin.FullSubcategory} (α : A ⟶ Z4)
    (hα : 2 • α = 0) : α ≫ g42 = 0 := by
  apply PFin.ι.map_injective
  ext (a : A.obj)
  have hα' : PFin.ι.map α + PFin.ι.map α = 0 := by
    calc PFin.ι.map α + PFin.ι.map α
        = PFin.ι.map (α + α) := (CategoryTheory.Functor.map_add PFin.ι).symm
      _ = PFin.ι.map (2 • α) := by rw [two_smul]
      _ = 0 := by rw [hα, CategoryTheory.Functor.map_zero]
  have ha : (PFin.ι.map α).hom a + (PFin.ι.map α).hom a = 0 := by
    have := congr_arg (fun t : PFin.ι.obj A ⟶ PFin.ι.obj Z4 => t.hom a) hα'
    simpa using this
  have hx : ∀ x : ZMod 4, x + x = 0 → Z4hom.hom x = 0 := by decide
  exact hx _ ha

lemma shortExact_S0 : (ShortComplex.mk f24 g42 fg_zero).ShortExact := by
  haveI : PFin.ι.PreservesMonomorphisms := PFin.preservesMonomorphisms_ι_of_isNormalEpiCategory
  haveI : PFin.ι.PreservesEpimorphisms := PFin.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have hf : Mono f24 := PFin.ι.mono_of_mono_map mono_Z2hom
  have hg : Epi g42 := PFin.ι.epi_of_epi_map epi_Z4hom
  have hex_hom : (ShortComplex.mk Z2hom Z4hom fg_zero_hom).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ZMod 4) hx
    fin_cases x
    · exact ⟨(0 : ZMod 2), rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨(1 : ZMod 2), rfl⟩
    · exfalso; revert hx; decide
  haveI : ∀ {X Y : PFin.FullSubcategory} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) PFin.ι :=
    fun f => PFin.preservesCokernels_ι f
  haveI : PFin.ι.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels PFin.ι
  have hex : (ShortComplex.mk f24 g42 fg_zero).Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    have h0 : IsZero (PFin.ι.obj (ShortComplex.mk f24 g42 fg_zero).homology) := by
      have hex_map : ((ShortComplex.mk f24 g42 fg_zero).map PFin.ι).Exact := hex_hom
      have isoH : ((ShortComplex.mk f24 g42 fg_zero).map PFin.ι).homology ≅
          PFin.ι.obj (ShortComplex.mk f24 g42 fg_zero).homology :=
        (ShortComplex.mk f24 g42 fg_zero).mapHomologyIso PFin.ι
      exact ((ShortComplex.exact_iff_isZero_homology _).1 hex_map).of_iso isoH.symm
    rw [IsZero.iff_id_eq_zero] at h0 ⊢
    apply PFin.ι.map_injective
    rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact { mono_f := hf, epi_g := hg, exact := hex }

abbrev C0 : Type 0 := SmallModel.{0} PFin.FullSubcategory

def e0 : PFin.FullSubcategory ≌ C0 := equivSmallModel.{0} PFin.FullSubcategory

instance instPreadditiveC0 : Preadditive C0 := Preadditive.ofFullyFaithful e0.fullyFaithfulInverse

instance instAdditiveE0Inv : e0.inverse.Additive :=
  e0.symm.fullyFaithfulFunctor.additive_ofFullyFaithful

instance instAdditiveE0Fun : e0.functor.Additive :=
  e0.symm.additive_inverse_of_FullyFaithful

instance instHasLimitsDiscreteC0 (J : Type) [Finite J] : HasLimitsOfShape (Discrete J) C0 :=
  Adjunction.hasLimitsOfShape_of_equivalence e0.inverse

instance instHasFiniteProductsC0 : HasFiniteProducts C0 := ⟨fun _ => inferInstance⟩

instance instAbelianC0 : Abelian C0 := abelianOfEquivalence e0.inverse

instance instHasDerivedC0 : HasDerivedCategory.{0} C0 := HasDerivedCategory.standard C0

abbrev CU1.{u} : Type u := ULift.{u} C0

instance instCatCU1.{u} : Category.{0} CU1.{u} := uliftCategory C0

abbrev CU.{v, u} : Type u := ULiftHom.{v} CU1.{u}

def E0.{v, u} : CU.{v, u} ≌ C0 := ULiftHom.equiv.symm.trans ULift.equivalence.symm

instance instPreadditiveCU.{v, u} : Preadditive CU.{v, u} :=
  Preadditive.ofFullyFaithful E0.fullyFaithfulFunctor

instance instAdditiveCUFun.{v, u} : (E0.{v, u}).functor.Additive :=
  E0.fullyFaithfulFunctor.additive_ofFullyFaithful

instance instAdditiveCUInv.{v, u} : (E0.{v, u}).inverse.Additive :=
  E0.additive_inverse_of_FullyFaithful

instance instHasLimitsDiscreteCU.{v, u} (J : Type) [Finite J] :
    HasLimitsOfShape (Discrete J) CU.{v, u} :=
  Adjunction.hasLimitsOfShape_of_equivalence E0.functor

instance instHasFiniteProductsCU.{v, u} : HasFiniteProducts CU.{v, u} :=
  ⟨fun _ => inferInstance⟩

instance instAbelianCU.{v, u} : Abelian CU.{v, u} := abelianOfEquivalence E0.functor

def instHasDerivedCU.{w, v, u} : HasDerivedCategory.{w} CU.{v, u} := by
  let Ec : CochainComplex C0 ℤ ≌ CochainComplex CU.{v, u} ℤ :=
    (E0.{v, u}).symm.mapHomologicalComplex (ComplexShape.up ℤ)
  let Q0 : CochainComplex C0 ℤ ⥤ DerivedCategory C0 := DerivedCategory.Q (C := C0)
  let L : CochainComplex CU.{v, u} ℤ ⥤ DerivedCategory C0 :=
    (E0.{v, u}).functor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q0
  have hL : L.IsLocalization (HomologicalComplex.quasiIso CU.{v, u} (ComplexShape.up ℤ)) := by
    refine CategoryTheory.Functor.IsLocalization.of_equivalence_source Q0
      (HomologicalComplex.quasiIso C0 (ComplexShape.up ℤ)) L
      (HomologicalComplex.quasiIso CU.{v, u} (ComplexShape.up ℤ)) Ec ?_ ?_ ?_
    · intro K L f hf
      haveI : QuasiIso f := hf
      exact MorphismProperty.le_isoClosure _ _
        (HomologicalComplex.quasiIso_map_of_preservesHomology f (E0.{v, u}).inverse)
    · intro K L f hf
      haveI : QuasiIso f := hf
      exact Localization.inverts Q0
        (HomologicalComplex.quasiIso C0 (ComplexShape.up ℤ)) _
        (HomologicalComplex.quasiIso_map_of_preservesHomology f (E0.{v, u}).functor)
    · exact (CategoryTheory.Functor.associator _ _ _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight
          (NatIso.mapHomologicalComplex (E0.{v, u}).counitIso (ComplexShape.up ℤ) ≪≫
            CategoryTheory.Functor.mapHomologicalComplexIdIso C0 (ComplexShape.up ℤ)) Q0 ≪≫
        CategoryTheory.Functor.leftUnitor _
  haveI : LocallySmall.{w} (DerivedCategory C0) :=
    ⟨fun X Y => ⟨⟨ULift.{w} (X ⟶ Y), ⟨Equiv.ulift.symm⟩⟩⟩⟩
  exact MorphismProperty.hasLocalizationOfLocallySmall'
    (HomologicalComplex.quasiIso CU.{v, u} (ComplexShape.up ℤ)) L

lemma isZero_homology_single_neg_one {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (A : C) :
    IsZero ((homologyFunctor C (-1)).obj ((singleFunctor C 0).obj A)) := by
  let e1 := ((SingleFunctors.evaluation C (DerivedCategory C) 0).mapIso
    (singleFunctorsPostcompQIso C)).app A
  let e2 := (homologyFunctorFactors C (-1)).app ((CochainComplex.singleFunctor C 0).obj A)
  have h0 : IsZero (((CochainComplex.singleFunctor C 0).obj A).homology (-1)) :=
    HomologicalComplex.isZero_single_obj_homology _ 0 A (-1) (by omega)
  exact h0.of_iso (((homologyFunctor C (-1)).mapIso e1 ≪≫ e2))

lemma isIso_of_col_zero {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B X'' : DerivedCategory C} {ψ : B ⟶ X''} {b : X'' ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (0 : A ⟶ B) ψ b ∈ distTriang (DerivedCategory C))
    (hB : IsZero ((homologyFunctor C (-1)).obj B)) :
    IsIso ((homologyFunctor C (-1)).map b) := by
  have hrot := rot_of_distTriang _ hT
  have hm : Mono ((homologyFunctor C (-1)).map b) := by
    change Mono ((homologyFunctor C (-1)).map (Triangle.mk (0 : A ⟶ B) ψ b).rotate.mor₂)
    rw [HomologySequence.mono_homologyMap_mor₂_iff _ hrot (-1)]
    exact hB.eq_of_src _ _
  have he : Epi ((homologyFunctor C (-1)).map b) := by
    change Epi ((homologyFunctor C (-1)).map (Triangle.mk (0 : A ⟶ B) ψ b).rotate.mor₂)
    rw [HomologySequence.epi_homologyMap_mor₂_iff _ hrot (-1) 0 (by omega)]
    have hmor3 : (Triangle.mk (0 : A ⟶ B) ψ b).rotate.mor₃ = 0 := by
      change -((0 : A ⟶ B)⟦(1 : ℤ)⟧') = 0
      rw [CategoryTheory.Functor.map_zero, neg_zero]
    rw [HomologySequence.δ, hmor3, CategoryTheory.Functor.shiftMap_zero]
    rfl
  exact isIso_of_mono_of_epi _

lemma counterexample_false.{w, v, u}
    (hmain : ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
      (T T' : Triangle (DerivedCategory C)), T ∈ distTriang _ → T' ∈ distTriang _ →
      ∀ φ : T ⟶ T',
      ∃ (T'' : Triangle (DerivedCategory C)) (ψ : T' ⟶ T'')
        (b₁ : T''.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) (b₂ : T''.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧)
        (b₃ : T''.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧),
        Triangle.mk φ.hom₁ ψ.hom₁ b₁ ∈ distTriang _ ∧
        Triangle.mk φ.hom₂ ψ.hom₂ b₂ ∈ distTriang _ ∧
        Triangle.mk φ.hom₃ ψ.hom₃ b₃ ∈ distTriang _ ∧
        T''.mor₁ ≫ b₂ = b₁ ≫ T.mor₁⟦(1 : ℤ)⟧' ∧
        T''.mor₂ ≫ b₃ = b₂ ≫ T.mor₂⟦(1 : ℤ)⟧' ∧
        T''.mor₃ ≫ b₁⟦(1 : ℤ)⟧' = -(b₃ ≫ T.mor₃⟦(1 : ℤ)⟧') ∧
        ∀ (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁),
          (∃ h, (ShortComplex.mk ((homologyFunctor C n₀).map T''.mor₁)
            ((homologyFunctor C n₀).map T''.mor₂) h).Exact) ∧
          (∃ h, (ShortComplex.mk ((homologyFunctor C n₀).map T''.mor₂)
            (HomologySequence.δ T'' n₀ n₁ hn) h).Exact) ∧
          (∃ h, (ShortComplex.mk (HomologySequence.δ T'' n₀ n₁ hn)
            ((homologyFunctor C n₁).map T''.mor₁) h).Exact)) : False := by
  let C := CU.{v, u}
  letI : HasDerivedCategory.{w} C := instHasDerivedCU.{w, v, u}
  let E : C ≌ PFin.FullSubcategory := (E0.{v, u}).trans e0.symm
  letI : E.functor.Additive :=
    { map_add := by
        intro X Y f g
        change e0.inverse.map ((E0.{v, u}).functor.map (f + g)) = _
        rw [(E0.{v, u}).functor.map_add, e0.inverse.map_add]
        rfl }
  letI : E.inverse.Additive :=
    { map_add := by
        intro X Y f g
        change (E0.{v, u}).inverse.map (e0.functor.map (f + g)) = _
        rw [e0.functor.map_add, (E0.{v, u}).inverse.map_add]
        rfl }
  let S := E.inverse.mapShortComplex.obj (ShortComplex.mk f24 g42 fg_zero)
  have hS : S.ShortExact := shortExact_S0.map_of_exact E.inverse
  let T := hS.singleTriangle
  let hT : T ∈ distTriang (DerivedCategory C) := hS.singleTriangle_distinguished
  let T' := T.rotate
  let hT' : T' ∈ distTriang (DerivedCategory C) := rot_of_distTriang _ hT
  let φ : T ⟶ T' :=
    { hom₁ := 0
      hom₂ := 0
      hom₃ := T.mor₃
      comm₁ := by simp
      comm₂ := by dsimp [T']; exact (comp_distTriang_mor_zero₂₃ T hT).trans zero_comp.symm
      comm₃ := by
        rw [CategoryTheory.Functor.map_zero, comp_zero]
        exact (comp_distTriang_mor_zero₂₃ T' hT').symm }
  obtain ⟨T'', ψ, b₁, b₂, b₃, hC₁, hC₂, hC₃, sq₁₂, sq₂₃, _, hLES⟩ := hmain C T T' hT hT' φ
  have hb₁ : IsIso ((homologyFunctor C (-1)).map b₁) :=
    isIso_of_col_zero hC₁ (isZero_homology_single_neg_one S.X₂)
  have hb₂ : IsIso ((homologyFunctor C (-1)).map b₂) :=
    isIso_of_col_zero hC₂ (isZero_homology_single_neg_one S.X₃)
  let H := homologyFunctor C (-1)
  haveI hb1' : IsIso (H.map b₁) := hb₁
  haveI hb2' : IsIso (H.map b₂) := hb₂
  let shiftIsoA (A : C) :
      H.obj (((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧) ≅ A :=
    { hom := ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
          ((singleFunctor C 0).obj A) ≫
        (singleFunctorCompHomologyFunctorIso C 0).hom.app A
      inv := (singleFunctorCompHomologyFunctorIso C 0).inv.app A ≫
        ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app
          ((singleFunctor C 0).obj A)
      hom_inv_id := by
        erw [assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
        rfl
      inv_hom_id := by
        erw [assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
        rfl }
  have shiftIso_nat {A B : C} (u : A ⟶ B) :
      H.map (((singleFunctor C 0).map u)⟦(1 : ℤ)⟧') ≫ (shiftIsoA B).hom =
        (shiftIsoA A).hom ≫ u := by
    have h1 :
        ((homologyFunctor C 0).shift (-1)).map (((singleFunctor C 0).map u)⟦(1 : ℤ)⟧') ≫
          ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj B) =
          ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            ((homologyFunctor C 0).shift 0).map ((singleFunctor C 0).map u) :=
      CategoryTheory.Functor.shiftIso_hom_naturality (homologyFunctor C 0) (1 : ℤ) (-1) 0
        (by decide) ((singleFunctor C 0).map u)
    have h2 :
        (homologyFunctor C 0).map ((singleFunctor C 0).map u) ≫
          (singleFunctorCompHomologyFunctorIso C 0).hom.app B =
          (singleFunctorCompHomologyFunctorIso C 0).hom.app A ≫ u :=
      (singleFunctorCompHomologyFunctorIso C 0).hom.naturality u
    have h1_assoc :
        (H.map (((singleFunctor C 0).map u)⟦(1 : ℤ)⟧') ≫
          ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj B)) ≫
          (singleFunctorCompHomologyFunctorIso C 0).hom.app B =
          (((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            (homologyFunctor C 0).map ((singleFunctor C 0).map u)) ≫
          (singleFunctorCompHomologyFunctorIso C 0).hom.app B :=
      congr_arg (fun t => t ≫ (singleFunctorCompHomologyFunctorIso C 0).hom.app B) h1
    have s1 :
        H.map (((singleFunctor C 0).map u)⟦(1 : ℤ)⟧') ≫ (shiftIsoA B).hom =
          (H.map (((singleFunctor C 0).map u)⟦(1 : ℤ)⟧') ≫
            ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
              ((singleFunctor C 0).obj B)) ≫
            (singleFunctorCompHomologyFunctorIso C 0).hom.app B :=
      (assoc _ _ _).symm
    have s3 :
        (((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            (homologyFunctor C 0).map ((singleFunctor C 0).map u)) ≫
          (singleFunctorCompHomologyFunctorIso C 0).hom.app B =
          ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            ((homologyFunctor C 0).map ((singleFunctor C 0).map u) ≫
              (singleFunctorCompHomologyFunctorIso C 0).hom.app B) :=
      assoc _ _ _
    have s4 :
        ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            ((homologyFunctor C 0).map ((singleFunctor C 0).map u) ≫
              (singleFunctorCompHomologyFunctorIso C 0).hom.app B) =
          ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            ((singleFunctorCompHomologyFunctorIso C 0).hom.app A ≫ u) :=
      congr_arg _ h2
    have s5 :
        ((homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app
            ((singleFunctor C 0).obj A) ≫
            ((singleFunctorCompHomologyFunctorIso C 0).hom.app A ≫ u) =
          (shiftIsoA A).hom ≫ u :=
      (assoc _ _ _).symm
    exact s1.trans (h1_assoc.trans (s3.trans (s4.trans s5)))
  obtain ⟨⟨h_comp, _⟩, _, _⟩ := hLES (-1) 0 (by omega)
  have h_gf : E.inverse.map g42 ≫ E.inverse.map f24 = 2 • 𝟙 (E.inverse.obj Z4) := by
    rw [← E.inverse.map_comp, gf_eq_two, CategoryTheory.Functor.map_nsmul,
      CategoryTheory.Functor.map_id]
  have h_two_v : 2 • H.map T''.mor₂ = 0 := by
    have hsq1 : H.map T''.mor₁ ≫ H.map b₂ = H.map b₁ ≫ H.map (T.mor₁⟦(1 : ℤ)⟧') := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sq₁₂]
    have hgf' : H.map (T.mor₂⟦(1 : ℤ)⟧') ≫ H.map (T.mor₁⟦(1 : ℤ)⟧') = 2 • 𝟙 _ := by
      have h1 : H.map (((singleFunctor C 0).map (E.inverse.map g42))⟦(1 : ℤ)⟧') =
          (shiftIsoA (E.inverse.obj Z4)).hom ≫ E.inverse.map g42 ≫
            (shiftIsoA (E.inverse.obj Z2)).inv := by
        rw [← Iso.cancel_iso_hom_right _ _ (shiftIsoA (E.inverse.obj Z2)), assoc, assoc,
          Iso.inv_hom_id, comp_id]
        exact shiftIso_nat (E.inverse.map g42)
      have h2 : H.map (((singleFunctor C 0).map (E.inverse.map f24))⟦(1 : ℤ)⟧') =
          (shiftIsoA (E.inverse.obj Z2)).hom ≫ E.inverse.map f24 ≫
            (shiftIsoA (E.inverse.obj Z4)).inv := by
        rw [← Iso.cancel_iso_hom_right _ _ (shiftIsoA (E.inverse.obj Z4)), assoc, assoc,
          Iso.inv_hom_id, comp_id]
        exact shiftIso_nat (E.inverse.map f24)
      have hgf'_aux :
          H.map (((singleFunctor C 0).map (E.inverse.map g42))⟦(1 : ℤ)⟧') ≫
            H.map (((singleFunctor C 0).map (E.inverse.map f24))⟦(1 : ℤ)⟧') = 2 • 𝟙 _ := by
        rw [h1, h2, assoc, assoc, Iso.inv_hom_id_assoc,
          ← assoc (E.inverse.map g42) (E.inverse.map f24),
          h_gf, Preadditive.nsmul_comp, Preadditive.comp_nsmul, id_comp, Iso.hom_inv_id]
      convert hgf'_aux <;> rfl
    let inv_b1 : H.obj (T.obj₁⟦(1 : ℤ)⟧) ⟶ H.obj T''.obj₁ := inv (H.map b₁)
    have h_inv1 : inv_b1 ≫ H.map T''.mor₁ ≫ H.map b₂ = H.map (T.mor₁⟦(1 : ℤ)⟧') :=
      (IsIso.inv_comp_eq (H.map b₁)).mpr hsq1
    have h_zero_step : H.map (T.mor₁⟦(1 : ℤ)⟧') ≫ inv (H.map b₂) ≫ H.map T''.mor₂ = 0 := by
      rw [← h_inv1]
      calc (inv_b1 ≫ H.map T''.mor₁ ≫ H.map b₂) ≫ inv (H.map b₂) ≫ H.map T''.mor₂
          = inv_b1 ≫ H.map T''.mor₁ ≫ (H.map b₂ ≫ inv (H.map b₂)) ≫ H.map T''.mor₂ := by
              simp only [assoc]
        _ = inv_b1 ≫ (H.map T''.mor₁ ≫ H.map T''.mor₂) := by
              rw [IsIso.hom_inv_id, id_comp]
        _ = 0 := by rw [h_comp, comp_zero]
    have key : 2 • (inv (H.map b₂) ≫ H.map T''.mor₂) = 0 := by
      calc 2 • (inv (H.map b₂) ≫ H.map T''.mor₂)
          = (2 • 𝟙 _) ≫ inv (H.map b₂) ≫ H.map T''.mor₂ := by
              rw [Preadditive.nsmul_comp, id_comp]
        _ = (H.map (T.mor₂⟦(1 : ℤ)⟧') ≫ H.map (T.mor₁⟦(1 : ℤ)⟧')) ≫
              inv (H.map b₂) ≫ H.map T''.mor₂ := by rw [hgf']
        _ = H.map (T.mor₂⟦(1 : ℤ)⟧') ≫ 0 := by erw [assoc, h_zero_step]; rfl
        _ = 0 := comp_zero
    rw [← Preadditive.comp_nsmul] at key
    have key2 := congr_arg (fun t => H.map b₂ ≫ t) key
    simpa only [IsIso.hom_inv_id_assoc, comp_zero] using key2
  have hC3' : T.rotate.rotate ∈ distTriang (DerivedCategory C) :=
    rot_of_distTriang _ hT'
  let iso3 := Pretriangulated.isoTriangleOfIso₁₂ _ _ hC₃ hC3' (Iso.refl _) (Iso.refl _)
    (by erw [comp_id, id_comp]; rfl)
  let e3 : T''.obj₃ ≅ T.obj₂⟦(1 : ℤ)⟧ := Triangle.π₃.mapIso iso3
  have hb3 : b₃ = e3.hom ≫ (-(T.mor₂⟦(1 : ℤ)⟧')) :=
    (comp_id b₃).symm.trans
      ((congr_arg (fun t => b₃ ≫ t)
        (CategoryTheory.Functor.map_id (shiftFunctor (DerivedCategory C) 1) T.obj₃)).symm.trans
        iso3.hom.comm₃)
  let e_obj2 : H.obj (T.obj₂⟦(1 : ℤ)⟧) ≅ E.inverse.obj Z4 :=
    show H.obj (((singleFunctor C 0).obj (E.inverse.obj Z4))⟦(1 : ℤ)⟧) ≅ E.inverse.obj Z4 from
      shiftIsoA (E.inverse.obj Z4)
  let e_obj3 : H.obj (T.obj₃⟦(1 : ℤ)⟧) ≅ E.inverse.obj Z2 :=
    show H.obj (((singleFunctor C 0).obj (E.inverse.obj Z2))⟦(1 : ℤ)⟧) ≅ E.inverse.obj Z2 from
      shiftIsoA (E.inverse.obj Z2)
  have h_T2_nat : H.map (T.mor₂⟦(1 : ℤ)⟧') ≫ e_obj3.hom = e_obj2.hom ≫ E.inverse.map g42 := by
    dsimp [e_obj2, e_obj3]
    convert shiftIso_nat (E.inverse.map g42) <;> rfl
  let β : E.functor.obj (H.obj T''.obj₂) ⟶ Z4 :=
    E.functor.map (H.map T''.mor₂ ≫ H.map e3.hom ≫ e_obj2.hom) ≫
      E.counitIso.hom.app Z4
  have hβ : 2 • β = 0 := by
    have h1 : 2 • (H.map T''.mor₂ ≫ H.map e3.hom ≫ e_obj2.hom) = 0 := by
      rw [← Preadditive.nsmul_comp, h_two_v, zero_comp]
    have h2 : 2 • E.functor.map (H.map T''.mor₂ ≫ H.map e3.hom ≫ e_obj2.hom) = 0 := by
      rw [← E.functor.map_nsmul, h1, CategoryTheory.Functor.map_zero]
    dsimp [β]
    rw [← Preadditive.nsmul_comp, h2, zero_comp]
  have hβg := two_smul_eq_zero_imp_comp_g42 β hβ
  have h_map_g_zero : H.map (T.mor₂⟦(1 : ℤ)⟧') = 0 := by
    have h1 : H.map T''.mor₂ ≫ H.map b₃ = H.map b₂ ≫ H.map (T.mor₂⟦(1 : ℤ)⟧') := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sq₂₃]
    have h2 : H.map T''.mor₂ ≫ H.map b₃ = 0 := by
      rw [hb3, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_neg,
        Preadditive.comp_neg, Preadditive.comp_neg, neg_eq_zero, ← assoc]
      rw [← Iso.cancel_iso_hom_right _ _ e_obj3, zero_comp, assoc, h_T2_nat]
      apply E.functor.map_injective
      rw [CategoryTheory.Functor.map_zero, ← cancel_mono (E.counitIso.hom.app Z2), zero_comp]
      calc E.functor.map ((H.map T''.mor₂ ≫ H.map e3.hom) ≫ e_obj2.hom ≫ E.inverse.map g42) ≫
              E.counitIso.hom.app Z2
          = E.functor.map (H.map T''.mor₂ ≫ H.map e3.hom ≫ e_obj2.hom) ≫
              (E.functor.map (E.inverse.map g42) ≫ E.counitIso.hom.app Z2) := by
              simp only [CategoryTheory.Functor.map_comp, assoc]
        _ = E.functor.map (H.map T''.mor₂ ≫ H.map e3.hom ≫ e_obj2.hom) ≫
              (E.counitIso.hom.app Z4 ≫ g42) := by
              congr 1
              exact E.counitIso.hom.naturality g42
        _ = β ≫ g42 := by dsimp [β]; rw [assoc]
        _ = 0 := hβg
    rw [← cancel_epi (H.map b₂), comp_zero, ← h1, h2]
  have hg_zero : g42 = 0 := by
    apply E.inverse.map_injective
    rw [CategoryTheory.Functor.map_zero, ← Iso.cancel_iso_hom_left e_obj2, comp_zero,
      ← h_T2_nat, h_map_g_zero, zero_comp]
  exact g42_ne_zero hg_zero

end

end OMA.P_mo_286086

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286086.main) :=
  fun h => OMA.P_mo_286086.counterexample_false h
