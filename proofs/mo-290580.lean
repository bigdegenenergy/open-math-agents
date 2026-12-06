import OMAStatements.S_mo_290580

open OMA.S_mo_290580
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Function

universe u
namespace OMA.P_mo_290580
variable {k : Type u} [Field k] {G : Type u} [CommGroup G]

noncomputable abbrev base := Spec (CommRingCat.of k)
noncomputable def scheme (k : Type u) [Field k] (G : Type u) :=
  Over.mk (Sigma.desc (fun _ : G => 𝟙 (base (k := k))))

noncomputable def inc (g : G) : base (k := k) ⟶ (scheme k G).left :=
  Sigma.ι (fun _ : G => base (k := k)) g

instance (g : G) : IsOpenImmersion (inc (k := k) g) := by
  exact (sigmaOpenCover (fun _ : G => base (k := k))).map_prop g

@[simp] lemma inc_base (g : G) : inc (k := k) g ≫ (scheme k G).hom = 𝟙 _ := by
  simp [inc, scheme]

noncomputable def label (x : (scheme k G).left) : G :=
  ((sigmaMk (fun _ : G => base (k := k))).symm x).1

@[simp] lemma label_inc (g : G) (x : base (k := k)) : label (inc g x) = g := by
  change ((sigmaMk (fun _ : G => base (k := k))).symm (Sigma.ι (fun _ : G => base (k := k)) g x)).1 = g
  rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma label_fiber (g : G) : {x | label (k := k) x = g} = Set.range (inc (k := k) g) := by
  ext x
  obtain ⟨⟨i,y⟩, rfl⟩ := (sigmaMk (fun _ : G => base (k := k))).surjective x
  simp only [sigmaMk_mk]
  change label (inc i y) = g ↔ inc i y ∈ Set.range (inc g)
  constructor
  · intro h
    rw [label_inc] at h
    subst g
    exact ⟨y,rfl⟩
  · rintro ⟨z,h⟩
    simpa using congrArg (label (k := k)) h.symm

lemma label_lc : IsLocallyConstant (label (k := k) (G := G)) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun g => by
    change IsOpen {x | label (k := k) x = g}
    rw [label_fiber]
    exact (inc (k := k) g).isOpenEmbedding.isOpen_range

noncomputable def presheaf (k : Type u) [Field k] (G : Type u) [CommGroup G] :
    (Over (base (k := k)))ᵒᵖ ⥤ CommGrpCat.{u} where
  obj X := CommGrpCat.of (LocallyConstant (unop X).left G)
  map f := CommGrpCat.ofHom (LocallyConstant.comapMonoidHom
    ⟨f.unop.left, f.unop.left.continuous⟩)
  map_id X := by ext f x; rfl
  map_comp f g := by ext h x; rfl

noncomputable def fiber {X : Scheme.{u}} (f : LocallyConstant X G) (g : G) : X.Opens :=
  ⟨{x | f x = g}, f.isLocallyConstant.isOpen_fiber g⟩

noncomputable def fiberColimit {X : Scheme.{u}} (f : LocallyConstant X G) :
    IsColimit (Cofan.mk X (fun g => (fiber f g).ι)) := by
  apply Nonempty.some
  apply nonempty_isColimit_cofanMk_of
  · simp only [Scheme.Opens.opensRange_ι]
    ext x
    simp [fiber, TopologicalSpace.Opens.mem_iSup]
  · intro i j hij
    change Disjoint (fiber f i).ι.opensRange (fiber f j).ι.opensRange
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, disjoint_iff]
    apply le_antisymm _ bot_le
    intro x h
    have hi : f x = i := h.1
    have hj : f x = j := h.2
    exact False.elim (hij (hi.symm.trans hj))

noncomputable def repr (k : Type u) [Field k] (G : Type u) [CommGroup G] :
    (presheaf k G ⋙ forget _).RepresentableBy (scheme k G) where
  homEquiv {X} := Equiv.ofBijective
    (fun a : X ⟶ scheme k G => (⟨label ∘ a.left, label_lc.comp_continuous a.left.continuous⟩ : LocallyConstant X.left G)) (by
      constructor
      · intro a b h
        apply Over.OverMorphism.ext
        let f : LocallyConstant X.left G := ⟨label ∘ a.left, label_lc.comp_continuous a.left.continuous⟩
        apply (fiberColimit f).hom_ext
        rintro ⟨g⟩
        change (fiber f g).ι ≫ a.left = (fiber f g).ι ≫ b.left
        have ha : Set.range ((fiber f g).ι ≫ a.left) ⊆ Set.range (inc (k := k) g) := by
          rintro _ ⟨x,rfl⟩
          rw [← label_fiber]
          exact x.2
        have hb : Set.range ((fiber f g).ι ≫ b.left) ⊆ Set.range (inc (k := k) g) := by
          rintro _ ⟨x,rfl⟩
          rw [← label_fiber]
          have e := congrArg (fun l : LocallyConstant X.left G => l x.1) h
          exact e.symm.trans x.2
        let l := IsOpenImmersion.lift (inc (k := k) g) _ ha
        let m := IsOpenImmersion.lift (inc (k := k) g) _ hb
        have hl := IsOpenImmersion.lift_fac (inc (k := k) g) _ ha
        have hm := IsOpenImmersion.lift_fac (inc (k := k) g) _ hb
        rw [← hl, ← hm]
        congr 1
        have hla := congrArg (fun t => t ≫ (scheme k G).hom) hl
        have hmb := congrArg (fun t => t ≫ (scheme k G).hom) hm
        simp only [Category.assoc, inc_base, Category.comp_id, Over.w] at hla hmb
        exact hla.trans hmb.symm
      · intro f
        change LocallyConstant X.left G at f
        let d := (fiberColimit f).desc (Cofan.mk _ fun g => ((fiber f g).ι ≫ X.hom) ≫ inc g)
        have hd (g : G) : (fiber f g).ι ≫ d = ((fiber f g).ι ≫ X.hom) ≫ inc g :=
          (fiberColimit f).fac _ ⟨g⟩
        refine ⟨Over.homMk d (by
          apply (fiberColimit f).hom_ext
          rintro ⟨g⟩
          change (fiber f g).ι ≫ (d ≫ (scheme k G).hom) = (fiber f g).ι ≫ X.hom
          rw [← Category.assoc, hd]; simp), ?_⟩
        change (⟨label ∘ d, label_lc.comp_continuous d.continuous⟩ : LocallyConstant X.left G) = f
        ext x
        let y : (fiber f (f x)).toScheme := ⟨x,rfl⟩
        have e := congrArg (fun t : (fiber f (f x)).toScheme ⟶ (scheme k G).left => label (t y)) (hd (f x))
        change label (d x) = label (inc (f x) (X.hom x)) at e
        change label (d x) = f x
        rw [label_inc] at e
        exact e)
  homEquiv_comp f g := by rfl

set_option maxHeartbeats 2000000 in
theorem counter : ¬ (∀ (k : Type u) [Field k], IsGlobalField k →
    ∀ (P : Over (Spec (CommRingCat.of k))) [GrpObj P] [IsCommMonObj P],
      Smooth P.hom → IsSeparated P.hom → LocallyOfFiniteType P.hom →
      HasStratification P →
      ∀ U : P.left.Opens, (U : Set P.left) = connectedComponent (identityPoint P) →
        LocallyOfFiniteType (U.ι ≫ P.hom) → QuasiCompact (U.ι ≫ P.hom) →
        HasProjectiveEmbedding (U.ι ≫ P.hom) →
        Group.FG (geometricComponentGroup P U)) := by
  intro h
  classical
  let k := ULift.{u} ℚ
  let G := Multiplicative (ULift.{u} (ℕ →₀ ZMod 2))
  let P := scheme k G
  let R := repr k G
  letI : CommGrpObj P := CommGrpObj.ofRepresentableBy P (presheaf k G) R
  have hk : IsGlobalField k := Or.inl (NumberField.of_ringEquiv ℚ k ULift.ringEquiv.symm)
  have hs : Smooth P.hom := by
    change Smooth (Sigma.desc (fun _ : G => 𝟙 (base (k := k))))
    letI : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
    let V := sigmaOpenCover (fun _ : G => base (k := k))
    haveI : ∀ i : V.I₀, IsAffine (V.X i) := fun _ => inferInstanceAs (IsAffine (base (k := k)))
    apply HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) V
    intro g
    let i : G := g
    change RingHom.Smooth ((inc (k := k) i ≫ (scheme k G).hom).appTop.hom)
    rw [inc_base, Scheme.Hom.id_appTop]
    exact RingHom.Smooth.id _
  have hf : LocallyOfFiniteType P.hom := inferInstance
  have hsep : IsSeparated P.hom := by
    let c : k →+* (G → k) := Pi.constRingHom _ _
    have he : P.hom = sigmaSpec (fun _ : G => CommRingCat.of k) ≫ Spec.map (CommRingCat.ofHom c) := by
      apply Sigma.hom_ext
      intro g
      simp [P, scheme, Category.assoc, ι_sigmaSpec, ← Spec.map_comp, c]
      exact (Spec.map_id (CommRingCat.of k)).symm
    rw [he]
    haveI : IsOpenImmersion (sigmaSpec (fun _ : G => CommRingCat.of k)) := inferInstance
    haveI hm : Mono (sigmaSpec (fun _ : G => CommRingCat.of k)) := IsOpenImmersion.mono _
    exact IsSeparated.stableUnderComposition.comp_mem _ _
      (@IsSeparated.isSeparated_of_mono _ _ _ hm) (by infer_instance)
  let U (g : G) := (inc (k := k) g).opensRange
  haveI hp (g : G) : IsIso ((U g).ι ≫ P.hom) := by
    let e := (inc (k := k) g).isoOpensRange
    have he : e.inv = (U g).ι ≫ P.hom := by
      calc
        e.inv = e.inv ≫ inc g ≫ P.hom := by
          change e.inv = e.inv ≫ inc g ≫ (scheme k G).hom
          rw [inc_base, Category.comp_id]
        _ = (U g).ι ≫ P.hom := by
          rw [← Category.assoc]
          exact congrArg (fun f => f ≫ P.hom) ((inc (k := k) g).isoOpensRange_inv_comp)
    rw [← he]
    infer_instance
  have hproj (g : G) : HasProjectiveEmbedding ((U g).ι ≫ P.hom) := by
    refine ⟨0, Over.homMk ((U g).ι ≫ P.hom) (by simp [projectiveSpace]), ?_⟩
    change IsClosedImmersion ((U g).ι ≫ P.hom)
    infer_instance
  have hstr : HasStratification P := by
    haveI : Countable G := Countable.of_equiv (ULift.{u} (ℕ →₀ ZMod 2)) Multiplicative.ofAdd
    refine ⟨G, inferInstance, U, ?_, ?_, ?_⟩
    · ext x
      simp [U, ← label_fiber, TopologicalSpace.Opens.mem_iSup]
      exact ⟨label x, rfl⟩
    · intro i j hij
      exact disjoint_opensRange_sigmaι (fun _ : G => base (k := k)) i j hij
    · intro g
      refine ⟨inferInstance, inferInstance, fun _ => ⊤, monotone_const, by simp, ?_⟩
      intro n
      refine ⟨0, Over.homMk ((⊤ : (U g).toScheme.Opens).ι ≫ (U g).ι ≫ P.hom)
        (by simp [projectiveSpace]), ?_⟩
      change IsImmersion ((⊤ : (U g).toScheme.Opens).ι ≫ (U g).ι ≫ P.hom)
      infer_instance
  let z := label (k := k) (G := G) (identityPoint P)
  have hu : (U z : Set P.left) = connectedComponent (identityPoint P) := by
    have hd : DiscreteTopology P.left := by
      apply (sigmaMk (fun _ : G => base (k := k))).discreteTopology
    rw [connectedComponent_eq_singleton]
    ext x
    change x ∈ Set.range (inc z) ↔ x = identityPoint P
    rw [← label_fiber]
    change label x = label (identityPoint P) ↔ x = identityPoint P
    obtain ⟨⟨i,y⟩, hi⟩ := (sigmaMk (fun _ : G => base (k := k))).surjective x
    obtain ⟨⟨j,w⟩, hj⟩ := (sigmaMk (fun _ : G => base (k := k))).surjective (identityPoint P)
    rw [← hi, ← hj]
    simp only [sigmaMk_mk]
    change label (inc i y) = label (inc j w) ↔ inc i y = inc j w
    rw [label_inc, label_inc]
    constructor
    · rintro rfl
      rw [Subsingleton.elim y w]
    · intro e
      simpa using congrArg (label (k := k)) e
  have hfg := h k hk P hs hsep hf hstr (U z) hu inferInstance inferInstance (hproj z)
  let A {X : Over (base (k := k))} : (X ⟶ P) ≃ LocallyConstant X.left G := R.homEquiv
  have Ac {X Y : Over (base (k := k))} (f : X ⟶ Y) (g : Y ⟶ P) :
      A (f ≫ g) = (A g).comap ⟨f.left, f.left.continuous⟩ := rfl
  let E : GeometricPoints P →* G :=
    { toFun := fun a => A a (IsLocalRing.closedPoint (AlgebraicClosure k))
      map_one' := by
        change A (CartesianMonoidalCategory.toUnit _ ≫ A.symm 1) _ = _
        rw [Ac, Equiv.apply_symm_apply]
        rfl
      map_mul' := by
        intro a b
        change A (CartesianMonoidalCategory.lift a b ≫ A.symm
          (A (CartesianMonoidalCategory.fst P P) * A (CartesianMonoidalCategory.snd P P))) _ = _
        rw [Ac, Equiv.apply_symm_apply]
        let l := CartesianMonoidalCategory.lift a b
        change (LocallyConstant.comapMonoidHom ⟨l.left, l.left.continuous⟩
          (A (CartesianMonoidalCategory.fst P P) * A (CartesianMonoidalCategory.snd P P))) _ = _
        rw [map_mul]
        change ((A (CartesianMonoidalCategory.fst P P)).comap ⟨l.left, l.left.continuous⟩ *
          (A (CartesianMonoidalCategory.snd P P)).comap ⟨l.left, l.left.continuous⟩) _ = _
        rw [← Ac, ← Ac, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
        rfl }
  have hz : z = 1 := by
    change A (MonObj.one (X := P)) _ = _
    change A (A.symm 1) _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hker : Subgroup.closure {a : GeometricPoints P | a.left (IsLocalRing.closedPoint (AlgebraicClosure k)) ∈ U z} ≤ E.ker := by
    rw [Subgroup.closure_le]
    intro a ha
    change E a = 1
    change label (a.left (IsLocalRing.closedPoint (AlgebraicClosure k))) = 1
    rw [← hz]
    change a.left (IsLocalRing.closedPoint (AlgebraicClosure k)) ∈ Set.range (inc z) at ha
    rw [← label_fiber] at ha
    exact ha
  let L := QuotientGroup.lift _ E hker
  have hsurj : Function.Surjective E := by
    intro g
    refine ⟨A.symm (LocallyConstant.const _ g), ?_⟩
    change A (A.symm _) _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  haveI : Group.FG G := Group.fg_of_surjective (f := L) (by
    intro g
    obtain ⟨a,rfl⟩ := hsurj g
    exact ⟨QuotientGroup.mk a,rfl⟩)
  have ht : IsMulTorsion G := by
    intro g
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, two_nsmul]
    apply ULift.down_injective
    change g.toAdd.down + g.toAdd.down = 0
    ext n
    simp [← two_mul, show (2 : ZMod 2) = 0 by decide]
  letI := CommGroup.finite_of_fg_isMulTorsion G ht
  exact not_finite G

end OMA.P_mo_290580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290580.main) := OMA.P_mo_290580.counter
