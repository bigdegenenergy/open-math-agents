import OMAStatements.S_mo_145821

open AlgebraicGeometry CategoryTheory Opposite
open GrothendieckTopology.Point.ofIsCofiltered

namespace OMA.P_mo_145821

universe u v

private def smallToSchemes (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.forget X

private instance (X : Scheme.{u}) :
    (smallToSchemes X).IsCocontinuous (Scheme.smallEtaleTopology X) Scheme.etaleTopology := by
  constructor
  intro U S hS
  change S ∈ Scheme.etaleTopology U.left at hS
  obtain ⟨cov, hcov⟩ : ∃ (cov : U.left.Cover (Scheme.precoverage @Etale)),
      Presieve.ofArrows cov.X cov.f ≤ S.arrows := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).1 hS
  let D (i : cov.I₀) : X.Etale :=
    letI : Etale (cov.f i) := cov.map_prop i
    letI : Etale U.hom := U.prop
    Scheme.Etale.mk (cov.f i ≫ U.hom)
  let f (i : cov.I₀) : D i ⟶ U := MorphismProperty.Over.homMk (cov.f i) rfl
  apply (Scheme.smallEtaleTopology X).superset_covering (S := Sieve.ofArrows D f)
  · rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    exact hcov _ _ ⟨i⟩
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).2
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, y, hy⟩ :=
      ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).1 cov.mem₀).1 x
    exact ⟨i, y, hy⟩

private noncomputable def geometricPoint {X : Scheme.{u}} (x : X) :
    Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶ X :=
  (Scheme.SpecToEquivOfField _ X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩

private lemma geometricPoint_apply {X : Scheme.{u}} (x : X) :
    geometricPoint x default = x := by
  simp [geometricPoint, Scheme.SpecToEquivOfField]

private noncomputable def neighborhoods {X : Scheme.{u}} (x : X) :=
  CategoryOfElements.π (Scheme.pointSmallEtale (geometricPoint x)).fiber ⋙ smallToSchemes X

private instance : LocallySmall.{u + 1} Scheme.{u} :=
  locallySmall_max.{u + 1, u, u + 1}

private instance {X : Scheme.{u}} (x : X) :
    InitiallySmall.{u + 1} (Scheme.pointSmallEtale (geometricPoint x)).fiber.Elements := by
  let : LocallySmall.{u + 1} (Scheme.pointSmallEtale (geometricPoint x)).fiber.Elements :=
    locallySmall_max.{u + 1, u, u + 1}
  exact initiallySmall_of_essentiallySmall _

private noncomputable def schemePoint {X : Scheme.{u}} (x : X) :
    Scheme.etaleTopology.Point.{u + 1} :=
  GrothendieckTopology.Point.ofIsCofiltered.{u + 1} (neighborhoods x)
    ((Scheme.pointSmallEtale (geometricPoint x)).map_aux (smallToSchemes X) Scheme.etaleTopology)

private lemma exists_etale_in_sieve {X : Scheme.{u}} (x : X) (S : Sieve X)
    (hS : ∀ s : (schemePoint x).fiber.obj X,
      ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : S g) (y : (schemePoint x).fiber.obj Y),
        (schemePoint x).fiber.map g y = s) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ X), Etale f ∧ S f ∧ ∃ z : Z, f z = x := by
  let B : (Scheme.pointSmallEtale (geometricPoint x)).fiber.Elements :=
    ⟨Scheme.Etale.mk (𝟙 X), Over.homMk (geometricPoint x) (by simp)⟩
  let p := neighborhoods x
  let s : (schemePoint x).fiber.obj X := fiberMk.{u + 1} (p := p) (U := B) (𝟙 X)
  obtain ⟨Y, g, hg, y, hy⟩ := hS s
  obtain ⟨V, a, ha⟩ := fiberMk_jointly_surjective (p := p) y
  have h : fiberMk.{u + 1} (a ≫ g) = fiberMk (p := p) (U := B) (𝟙 X) := by
    rw [← fiber_map_fiberMk, ha]
    exact hy
  let W := IsCofiltered.min V B
  let l : W ⟶ V := IsCofiltered.minToLeft V B
  let r : W ⟶ B := IsCofiltered.minToRight V B
  have hw : fiberMk.{u + 1} (p.map l ≫ (a ≫ g)) = fiberMk (p.map r ≫ 𝟙 X) := by
    have hr : fiberMk.{u + 1} (p.map r ≫ 𝟙 X) = fiberMk (p := p) (U := B) (𝟙 X) :=
      fiberMk_map_comp (p := p) r (𝟙 X)
    rw [fiberMk_map_comp, hr]
    exact h
  obtain ⟨Z, q, hq⟩ := exists_of_fiberMk_eq_fiberMk hw
  have hhom : (p.map q ≫ p.map r) = Z.fst.hom := by
    change (q ≫ r).1.left = Z.fst.hom
    have he := Over.w ((Scheme.Etale.forget X).map (q ≫ r).1)
    change (q ≫ r).1.left ≫ 𝟙 X = Z.fst.hom at he
    exact (Category.comp_id ((q ≫ r).1.left : Z.fst.left ⟶ X)).symm.trans he
  have hmem : S Z.fst.hom := by
    have he : (p.map q ≫ p.map l) ≫ (a ≫ g) = Z.fst.hom := by
      have he' : (p.map q ≫ p.map l) ≫ (a ≫ g) = p.map q ≫ p.map r := by
        exact (Category.assoc ..).trans
          (hq.trans (congrArg (fun k ↦ p.map q ≫ k) (Category.comp_id (p.map r))))
      exact he'.trans hhom
    exact he ▸ S.downward_closed (S.downward_closed hg a) (p.map q ≫ p.map l)
  have hgeo : Z.snd.left ≫ Z.fst.hom = geometricPoint x := Over.w Z.snd
  let z : Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶ Z.fst.left :=
    Z.snd.left
  refine ⟨Z.fst.left, Z.fst.hom, inferInstance, hmem, z default, ?_⟩
  change z ≫ Z.fst.hom = geometricPoint x at hgeo
  rw [← Scheme.Hom.comp_apply, hgeo, geometricPoint_apply]

private lemma covering_of_etale_hits {X : Scheme.{u}} (S : Sieve X)
    (hx : ∀ x : X, ∃ (Z : Scheme.{u}) (f : Z ⟶ X), Etale f ∧ S f ∧ ∃ z : Z, f z = x) :
    S ∈ Scheme.etaleTopology X := by
  classical
  choose Z f hf hm z hz using hx
  let cov : X.Cover (Scheme.precoverage @Etale) :=
    Scheme.Cover.mkOfCovers X Z f (fun x ↦ ⟨x, z x, hz x⟩) hf
  refine (Scheme.mem_grothendieckTopology_iff (P := @Etale)).2 ⟨cov, ?_⟩
  change Presieve.ofArrows Z f ≤ S.arrows
  rintro _ _ ⟨x⟩
  exact hm x

private noncomputable def schemePoints (i : Σ X : Scheme.{u}, X) :
    Scheme.etaleTopology.Point.{u + 1} :=
  schemePoint i.2

private noncomputable def trackedPoint (X : Scheme.{u}) (x : X) :
    (ObjectProperty.ofObj schemePoints.{u}).FullSubcategory where
  obj := schemePoints ⟨X, x⟩
  property := ObjectProperty.ofObj_apply schemePoints ⟨X, x⟩

private lemma schemes_haveEnoughPoints : Scheme.etaleTopology.{u}.HasEnoughPoints.{u + 1} := by
  have hc : (ObjectProperty.ofObj schemePoints.{u}).IsConservativeFamilyOfPoints := by
    refine ObjectProperty.IsConservativeFamilyOfPoints.mk' (J := Scheme.etaleTopology.{u})
      (P := ObjectProperty.ofObj schemePoints.{u}) ?_
    intro X S hS
    apply covering_of_etale_hits S
    intro x
    exact exists_etale_in_sieve x S (hS (trackedPoint X x))
  exact ⟨ObjectProperty.ofObj schemePoints.{u}, inferInstance, hc⟩

private lemma covering_iff_pointLifting (C : Type u) [Category.{v} C]
    (J : GrothendieckTopology C) [J.HasEnoughPoints.{max u v}] (U : C) (S : Sieve U) :
    S ∈ J U ↔ ∀ A : J.Point.{max u v}, OMA.S_mo_145821.PointLifting S A := by
  constructor
  · intro hS A x
    obtain ⟨Y, g, hg, y, hy⟩ := A.jointly_surjective S hS x
    exact ⟨Y, g, hg, y, hy⟩
  · intro h
    obtain ⟨P, _, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty J
    obtain ⟨ι, V, f, rfl⟩ := S.exists_eq_ofArrows
    apply (hP.jointly_reflect_ofArrows_mem_of_small f).2
    intro A x
    obtain ⟨Y, g, hg, y, rfl⟩ := h A.obj x
    obtain ⟨i, k, rfl⟩ := Sieve.ofArrows.exists hg
    exact ⟨i, A.obj.fiber.map k y, by simp⟩

private lemma weak_test_counterexample :
    ∃ (C : Type 1) (_ : Category.{0} C) (J : GrothendieckTopology C) (U : C) (S : Sieve U),
      J.HasEnoughPoints.{1} ∧ S ∉ J U ∧
        ∀ A : J.Point.{1}, OMA.S_mo_145821.PointNonempty S A := by
  let f : Unit ⟶ Bool := ↾fun _ ↦ false
  let S := Sieve.ofArrows (fun _ : Unit ↦ Unit) (fun _ ↦ f)
  refine ⟨Type, inferInstance, ⊥, Bool, S,
    ⟨GrothendieckTopology.pointsBot.{1} Type, inferInstance,
      GrothendieckTopology.isConservative_pointsBot.{1} Type⟩, ?_, ?_⟩
  · intro h
    have hm : S (𝟙 Bool) := by
      rwa [GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top] at h
    obtain ⟨i, k, hk⟩ := Sieve.ofArrows.exists hm
    cases i
    have he := congrArg (fun g : Bool ⟶ Bool ↦ g true) hk
    change true = false at he
    cases he
  · intro A hx
    let k : Bool ⟶ Unit := ↾fun _ ↦ ()
    exact ⟨Unit, f, Sieve.ofArrows_mk _ _ (), ⟨A.fiber.map k hx.some⟩⟩

private lemma big_etale_enough (X : Scheme.{u}) :
    (Scheme.etaleTopology.over X).HasEnoughPoints.{u + 1} := by
  let : Scheme.etaleTopology.{u}.HasEnoughPoints.{u + 1} := schemes_haveEnoughPoints
  infer_instance

end OMA.P_mo_145821

theorem OMA.solution : type_of% @OMA.S_mo_145821.main := by
  exact ⟨OMA.P_mo_145821.big_etale_enough, OMA.P_mo_145821.covering_iff_pointLifting,
    OMA.P_mo_145821.weak_test_counterexample⟩
