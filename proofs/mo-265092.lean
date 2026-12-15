import OMAStatements.S_mo_265092

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open OMA.S_mo_265092

namespace OMA.P_mo_265092

universe u v u' v'

private lemma localization_isZero {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] {A : C} (hA : IsZero A) : IsZero (L.obj A) := by
  let F : D ⥤ D := (Functor.const D).obj (L.obj A)
  let toL : L ⋙ F ⟶ L :=
    { app := fun X => L.map (hA.to_ X)
      naturality := fun X Y f => by
        change 𝟙 _ ≫ L.map (hA.to_ Y) = L.map (hA.to_ X) ≫ L.map f
        rw [id_comp, ← L.map_comp, hA.eq_of_src (hA.to_ X ≫ f) (hA.to_ Y)] }
  let fromL : L ⟶ L ⋙ F :=
    { app := fun X => L.map (hA.from_ X)
      naturality := fun X Y f => by
        change L.map f ≫ L.map (hA.from_ Y) = L.map (hA.from_ X) ≫ 𝟙 _
        rw [comp_id, ← L.map_comp, hA.eq_of_tgt (f ≫ hA.from_ Y) (hA.from_ X)] }
  let toD := Localization.liftNatTrans L W (L ⋙ F) L F (𝟭 D) toL
  let fromD := Localization.liftNatTrans L W L (L ⋙ F) (𝟭 D) F fromL
  have hto : toD.app (L.obj A) = 𝟙 (L.obj A) := by
    simp [toD, toL, hA.to_eq (𝟙 A)]
  have hfrom : fromD.app (L.obj A) = 𝟙 (L.obj A) := by
    simp [fromD, fromL, hA.from_eq (𝟙 A)]
  refine ⟨fun Y => ⟨⟨⟨toD.app Y⟩, ?_⟩⟩, fun Y => ⟨⟨⟨fromD.app Y⟩, ?_⟩⟩⟩
  · intro f
    have h := toD.naturality f
    change 𝟙 _ ≫ toD.app Y = toD.app (L.obj A) ≫ f at h
    change f = toD.app Y
    calc
      f = 𝟙 (L.obj A) ≫ f := (id_comp f).symm
      _ = toD.app (L.obj A) ≫ f := congrArg (fun t : L.obj A ⟶ L.obj A => t ≫ f) hto.symm
      _ = toD.app Y := h.symm.trans (id_comp (toD.app Y))
  · intro f
    have h := fromD.naturality f
    change f ≫ fromD.app (L.obj A) = fromD.app Y ≫ 𝟙 _ at h
    simpa [hfrom] using h

private lemma terminalSphere_isZero (C : Type u) [Category.{v} C] [HasZeroObject C]
    [HasBinaryCoproducts C] : IsZero (terminalSphere C) := by
  have h : IsZero (⊤_ C) :=
    (isZero_zero C).of_iso (HasZeroObject.zeroIsoTerminal (C := C)).symm
  have hi : IsInitial (terminalSphere C) := by
    change IsInitial ((⊤_ C) ⨿ (⊤_ C))
    refine IsInitial.ofUniqueHom (fun Y => coprod.desc (h.to_ Y) (h.to_ Y)) ?_
    intro Y f
    exact coprod.hom_ext (h.eq_of_src _ _) (h.eq_of_src _ _)
  exact (isZero_zero C).of_iso ((isZero_zero C).isoIsInitial hi).symm

open CochainComplex.HomComplex

section Cochains

variable {R : Type} [CommRing R]

private noncomputable abbrev ringGenerator (R : Type) [CommRing R] (j : ℤ) :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) j).obj (ModuleCat.of R R)

private noncomputable def ringHom (M : ModuleCat.{0} R) :
    M ≃+ (ModuleCat.of R R ⟶ M) :=
  (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R ℕ M).toAddEquiv).symm

private lemma ringHom_one {M : ModuleCat.{0} R} (x : M) : ringHom M x 1 = x :=
  (ringHom M).symm_apply_apply x

private lemma ringHom_ext {M : ModuleCat.{0} R} {f g : ModuleCat.of R R ⟶ M}
    (h : f 1 = g 1) : f = g :=
  (ringHom M).symm.injective h

private abbrev middle (K : CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ) :=
  K.sc' (j - 1) j (j + 1)

private noncomputable def cycleCocycle (K : CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ)
    (x : LinearMap.ker (K.d j (j + 1)).hom) : Cocycle (ringGenerator R j) K 0 :=
  Cocycle.fromSingleMk (ringHom (K.X j) x.val) (add_zero j) (j + 1) rfl (by
    apply ringHom_ext
    change (K.d j (j + 1)) (ringHom (K.X j) x.val 1) = 0
    rw [ringHom_one]
    exact x.property)

private noncomputable def cyclesToCocycles (K : CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ) :
    LinearMap.ker (K.d j (j + 1)).hom ≃+ Cocycle (ringGenerator R j) K 0 := by
  let f : LinearMap.ker (K.d j (j + 1)).hom →+ Cocycle (ringGenerator R j) K 0 :=
    { toFun := cycleCocycle K j
      map_zero' := by
        unfold cycleCocycle
        simp only [Submodule.coe_zero, map_zero, Cocycle.fromSingleMk_zero]
      map_add' := by
        intro x y
        unfold cycleCocycle
        simp only [Submodule.coe_add, map_add]
        exact Cocycle.fromSingleMk_add (ringHom (K.X j) x.val)
          (ringHom (K.X j) y.val) (add_zero j) (j + 1) rfl _ _ }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply (ringHom (K.X j)).injective
    apply (Cochain.fromSingleEquiv (K := K) (add_zero j)).symm.injective
    exact congrArg (fun t : Cocycle (ringGenerator R j) K 0 => t.1) h
  · intro a
    obtain ⟨g, hg, heq⟩ := Cocycle.fromSingleMk_surjective a j (add_zero j) (j + 1) rfl
    have hx : g 1 ∈ LinearMap.ker (K.d j (j + 1)).hom := by
      have h := congrArg (fun t : ModuleCat.of R R ⟶ K.X (j + 1) => t 1) hg
      exact h
    refine ⟨⟨g 1, hx⟩, ?_⟩
    change cycleCocycle K j ⟨g 1, hx⟩ = a
    have he : ringHom (K.X j) (g 1) = g := ringHom_ext (ringHom_one _)
    unfold cycleCocycle
    simpa only [he] using heq

private lemma mem_coboundaries_iff_mem_range (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (j : ℤ) (x : LinearMap.ker (K.d j (j + 1)).hom) :
    cyclesToCocycles K j x ∈ coboundaries (ringGenerator R j) K 0 ↔
      x ∈ LinearMap.range (middle K j).moduleCatToCycles := by
  change cycleCocycle K j x ∈ _ ↔ _
  unfold cycleCocycle
  rw [Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (j - 1) (by omega)]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g 1, Subtype.ext ?_⟩
    have h : (K.d (j - 1) j) (g 1) = ringHom (K.X j) x.val 1 :=
      congrArg (fun t : ModuleCat.of R R ⟶ K.X j => t 1) hg
    rw [ringHom_one] at h
    exact h
  · rintro ⟨y, hy⟩
    change K.X (j - 1) at y
    refine ⟨ringHom (K.X (j - 1)) y, ringHom_ext ?_⟩
    change (K.d (j - 1) j) (ringHom (K.X (j - 1)) y 1) = ringHom (K.X j) x.val 1
    rw [ringHom_one, ringHom_one]
    exact congrArg Subtype.val hy

private noncomputable def cohomologyEquiv (K : CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ) :
    K.homology j ≃+ CohomologyClass (ringGenerator R j) K 0 := by
  let S := middle K j
  let B := (LinearMap.range S.moduleCatToCycles).toAddSubgroup
  let e := cyclesToCocycles K j
  have hb : B.map e.toAddMonoidHom = coboundaries (ringGenerator R j) K 0 := by
    ext a
    obtain ⟨x, rfl⟩ := e.surjective a
    change (∃ y, y ∈ B ∧ e y = e x) ↔ _
    constructor
    · rintro ⟨y, hy, h⟩
      have : y = x := e.injective h
      subst y
      exact (mem_coboundaries_iff_mem_range K j x).2 hy
    · intro h
      exact ⟨x, (mem_coboundaries_iff_mem_range K j x).1 h, rfl⟩
  let iso := K.homologyIsoSc' (j - 1) j (j + 1)
    ((ComplexShape.up ℤ).prev_eq' (by change j - 1 + 1 = j; omega))
    ((ComplexShape.up ℤ).next_eq' rfl)
  exact (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.toAddEquiv |>.trans
    (QuotientAddGroup.congr B _ e hb)

end Cochains

private lemma generator_isKProjective (j : ℤ) : (integerGenerator j).IsKProjective := by
  change ((CochainComplex.singleFunctor IntegerModules j).obj (ModuleCat.of ℤ ℤ)).IsKProjective
  have hprojective (n : ℤ) :
      Projective (((CochainComplex.singleFunctor IntegerModules j).obj (ModuleCat.of ℤ ℤ)).X n) := by
    change Projective (((HomologicalComplex.single IntegerModules (.up ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).X n)
    by_cases h : n = j
    · subst n
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) j
        (ModuleCat.of ℤ ℤ)).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).projective
  exact CochainComplex.isKProjective_of_projective _ j

private lemma generator_recovers_homology (K : IntegerComplex) (j : ℤ) :
    letI := integerDerived
    Nonempty ((DerivedCategory.Q.obj (integerGenerator j) ⟶ DerivedCategory.Q.obj K) ≃+
      K.homology j) := by
  let := integerDerived
  let := generator_isKProjective j
  let A := integerGenerator j
  let F := HomotopyCategory.quotient IntegerModules (.up ℤ)
  let G : HomotopyCategory IntegerModules (.up ℤ) ⥤ DerivedCategory IntegerModules :=
    DerivedCategory.Qh
  let e := (CohomologyClass.homAddEquiv (K := A) (L := K) (n := 0)).trans
    (AddEquiv.ofBijective (G.mapAddHom (X := F.obj A) (Y := F.obj (K⟦(0 : ℤ)⟧)))
      (CochainComplex.IsKProjective.Qh_map_bijective A _))
  let hA := (DerivedCategory.quotientCompQhIso IntegerModules).app A
  let hK := (DerivedCategory.quotientCompQhIso IntegerModules).app (K⟦(0 : ℤ)⟧) ≪≫
    DerivedCategory.Q.mapIso ((shiftFunctorZero IntegerComplex ℤ).app K)
  let move := (CategoryTheory.Linear.homCongr ℤ hA hK).toAddEquiv
  exact ⟨((cohomologyEquiv K j).trans (e.trans move)).symm⟩

end OMA.P_mo_265092

open OMA.P_mo_265092 in
theorem OMA.solution : type_of% @OMA.S_mo_265092.main := by
  refine ⟨?_, generator_recovers_homology⟩
  intro C _ _ _ W
  have h := localization_isZero W.Q W (terminalSphere_isZero C)
  refine ⟨h, fun A q hq => ?_⟩
  let := Localization.inverts W.Q W q hq
  exact h.of_iso (asIso (W.Q.map q))
