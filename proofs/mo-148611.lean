import OMAStatements.S_mo_148611

open CategoryTheory Matrix OMA.S_mo_148611

namespace OMA.P_mo_148611

universe u v w

variable {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q}

lemma eqToHom_label {x y : Transport d} (h : x = y) :
    (eqToHom h : x ⟶ y).val = 1 := by
  subst y
  rfl

lemma transportFunctor_ext {C : Type v} [Category.{w} C] {F H : C ⥤ Transport d}
    (hv : ∀ x, (F.obj x).unit = (H.obj x).unit)
    (he : ∀ (x y : C) (f : x ⟶ y), (F.map f).val = (H.map f).val) : F = H := by
  have ho (x : C) : F.obj x = H.obj x := by
    cases eF : F.obj x
    cases eH : H.obj x
    have h := hv x
    rw [eF, eH] at h
    exact congrArg Transport.mk h
  refine CategoryTheory.Functor.ext ho (fun x y f => ?_)
  apply Subtype.ext
  change (F.map f).val =
    ((eqToHom (ho y).symm : H.obj y ⟶ F.obj y).val * (H.map f).val) *
      (eqToHom (ho x) : F.obj x ⟶ H.obj x).val
  rw [eqToHom_label, eqToHom_label, mul_one, one_mul]
  exact he x y f

lemma singleFunctor_ext {C : Type v} [Category.{w} C] {F H : C ⥤ SingleObj G}
    (he : ∀ (x y : C) (f : x ⟶ y), (F.map f : G) = (H.map f : G)) : F = H := by
  have ho (x : C) : F.obj x = H.obj x := Subsingleton.elim _ _
  refine CategoryTheory.Functor.ext ho (fun x y f => ?_)
  have h {i j : SingleObj G} (e : i = j) : (eqToHom e : G) = 1 := by
    subst j
    rfl
  change (F.map f : G) =
    ((eqToHom (ho y).symm : G) * (H.map f : G)) * (eqToHom (ho x) : G)
  simpa only [h, mul_one, one_mul] using he x y f

def initialArrow {n : ℕ} (i : Fin (n + 1)) : 0 ⟶ i :=
  homOfLE (Fin.zero_le i)

lemma initialArrow_comp {n : ℕ} {i j : Fin (n + 1)} (f : i ⟶ j) :
    initialArrow i ≫ f = initialArrow j :=
  Subsingleton.elim _ _

def liftSimplex {n : ℕ} (s : ComposableArrows (SingleObj G) n) (q : Q) :
    ComposableArrows (Transport d) n where
  obj i := ⟨d (s.map (initialArrow i)) * q⟩
  map {i j} f := ⟨s.map f, by
    change d (s.map f) * (d (s.map (initialArrow i)) * q) =
      d (s.map (initialArrow j)) * q
    have h : (s.map f : G) * s.map (initialArrow i) = s.map (initialArrow j) := by
      change s.map (initialArrow i) ≫ s.map f = s.map (initialArrow j)
      rw [← s.map_comp, initialArrow_comp]
    rw [← mul_assoc, ← map_mul, h]⟩
  map_id i := Subtype.ext (s.map_id i)
  map_comp f g := Subtype.ext (s.map_comp f g)

lemma liftSimplex_initial {n : ℕ} (s : ComposableArrows (SingleObj G) n) (q : Q) :
    ((liftSimplex (d := d) s q).obj 0).unit = q := by
  have h : initialArrow (n := n) 0 = 𝟙 0 := Subsingleton.elim _ _
  change d (s.map (initialArrow 0)) * q = q
  rw [h, s.map_id, SingleObj.id_as_one, map_one, one_mul]

lemma liftSimplex_project {n : ℕ} (s : ComposableArrows (SingleObj G) n) (q : Q) :
    liftSimplex (d := d) s q ⋙ Transport.project d = s :=
  singleFunctor_ext (fun _ _ _ => rfl)

lemma liftSimplex_unique {n : ℕ} (s : ComposableArrows (Transport d) n) :
    liftSimplex (s ⋙ Transport.project d) (s.obj 0).unit = s := by
  apply transportFunctor_ext
  · intro i
    exact (s.map (initialArrow i)).property
  · intros
    rfl

lemma simplex_bijective (n : ℕ) :
    Function.Bijective (fun s : ComposableArrows (Transport d) n =>
      ((s.obj 0).unit, s ⋙ Transport.project d)) := by
  refine ⟨?_, ?_⟩
  · intro s t h
    have hq := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    exact (liftSimplex_unique s).symm.trans
      ((congrArg₂ liftSimplex hs hq).trans (liftSimplex_unique t))
  · rintro ⟨q, s⟩
    exact ⟨liftSimplex s q, Prod.ext (liftSimplex_initial s q) (liftSimplex_project s q)⟩

lemma includeSL_equivalence (R : Type u) [CommRing R] (r : ℕ) :
    (includeSL R r).IsEquivalence := by
  constructor
  case full =>
    constructor
    intro x y f
    have hf : det R r f.val = 1 := by simpa [includeSL] using f.property
    refine ⟨⟨f.val.val, congrArg Units.val hf⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rfl
  case faithful =>
    constructor
    intro x y f g h
    apply Subtype.ext
    exact congrArg (fun p => p.val.val) h
  case essSurj =>
    constructor
    intro x
    obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := Fin (r + 1)) x.unit
    have f : (includeSL R r).obj (SingleObj.star _) ⟶ x :=
      ⟨g, by simpa [includeSL] using hg⟩
    exact ⟨SingleObj.star _, ⟨asIso f⟩⟩

end OMA.P_mo_148611

open OMA.P_mo_148611

theorem OMA.solution : type_of% @OMA.S_mo_148611.main := by
  constructor
  · intro R _ r
    refine ⟨includeSL_equivalence R r, singleFunctor_ext (fun _ _ _ => rfl),
      simplex_bijective, ?_, ?_, ?_⟩
    · apply transportFunctor_ext
      · intro x
        exact mul_one x.unit
      · intros
        rfl
    · intro a b
      apply transportFunctor_ext
      · intro x
        exact mul_assoc x.unit a b
      · intros
        rfl
    · intro a
      exact singleFunctor_ext (fun _ _ _ => rfl)
  · intro r
    constructor
    · intro R S f a
      apply transportFunctor_ext
      · intro x
        exact (Units.map f.hom.toMonoidHom).map_mul x.unit a
      · intros
        rfl
    · intro C _ A D _ L hL
      have he : IsIso (L.map ((testNerve A).map (affineCompare r))) :=
        hL (affineCompare r) (fun c => includeSL_equivalence (A.obj c) r)
      letI := he
      refine ⟨asIso (L.map ((testNerve A).map (affineCompare r))), ?_⟩
      have hFactor : affineCompare r ≫ affineProject r = affineInclusion r := by
        apply NatTrans.ext
        funext R
        exact Cat.ext (singleFunctor_ext (fun _ _ _ => rfl))
      rw [asIso_hom, ← L.map_comp, ← (testNerve A).map_comp, hFactor]
