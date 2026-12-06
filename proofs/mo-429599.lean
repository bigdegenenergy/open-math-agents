import OMAStatements.S_mo_429599

open OMA.S_mo_429599
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped OMA.S_mo_429599

namespace OMA.P_mo_429599

noncomputable def pairLift (C : Cat.{0,0}) : Cat.of (C × C) ⟶ C ⊗ C :=
  lift (CategoryTheory.Prod.fst C C).toCatHom (CategoryTheory.Prod.snd C C).toCatHom

lemma pairLift_fst (C : Cat.{0,0}) : pairLift C ≫ fst C C =
    (CategoryTheory.Prod.fst C C).toCatHom := by
  unfold pairLift
  erw [lift_fst]

lemma pairLift_snd (C : Cat.{0,0}) : pairLift C ≫ snd C C =
    (CategoryTheory.Prod.snd C C).toCatHom := by
  unfold pairLift
  erw [lift_snd]

noncomputable def mult (A : CommGrp Cat.{0,0}) : A.X × A.X ⥤ A.X :=
  (pairLift A.X ≫ μ[A.X]).toFunctor

lemma objEq {X Y : Cat.{0,0}} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f.toFunctor.obj x = g.toFunctor.obj x := by subst h; rfl

lemma mult_map {A B : CommGrp Cat.{0,0}} (u : A ⟶ B) (x y : A.X) :
    (U.map u).toFunctor.obj ((mult A).obj (x,y)) =
      (mult B).obj ((U.map u).toFunctor.obj x, (U.map u).toFunctor.obj y) := by
  let f : A.X ⟶ B.X := U.map u
  letI : IsMonHom f := u.hom.hom.isMonHom_hom
  let F : Cat.of (A.X × A.X) ⟶ Cat.of (B.X × B.X) :=
    (f.toFunctor.prod f.toFunctor).toCatHom
  have he : pairLift A.X ≫ (f ⊗ₘ f) = F ≫ pairLift B.X := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, pairLift_fst,
        Category.assoc, pairLift_fst]
      rfl
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, pairLift_snd,
        Category.assoc, pairLift_snd]
      rfl
  have h : (pairLift A.X ≫ μ[A.X]) ≫ f =
      F ≫ (pairLift B.X ≫ μ[B.X]) := by
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, he, Category.assoc]
  exact objEq h (x,y)

lemma mult_comm (B : CommGrp Cat.{0,0}) (x y : B.X) :
    (mult B).obj (x,y) = (mult B).obj (y,x) := by
  let F : Cat.of (B.X × B.X) ⟶ Cat.of (B.X × B.X) :=
    ((CategoryTheory.Prod.snd B.X B.X).prod' (CategoryTheory.Prod.fst B.X B.X)).toCatHom
  have he : pairLift B.X ≫ (β_ B.X B.X).hom = F ≫ pairLift B.X := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, pairLift_snd, Category.assoc, pairLift_fst]
      rfl
    · rw [Category.assoc, braiding_hom_snd, pairLift_fst, Category.assoc, pairLift_snd]
      rfl
  have h : pairLift B.X ≫ μ[B.X] = F ≫ (pairLift B.X ≫ μ[B.X]) := by
    rw [← Category.assoc, ← he, Category.assoc, IsCommMonObj.mul_comm]
  exact objEq h (x,y)

noncomputable instance : PreservesFiniteProducts typeToCat.{0} :=
  haveI := Cat.connectedComponentsTypeToCatAdj.isRightAdjoint
  inferInstance

noncomputable instance : typeToCat.{0}.Braided :=
  Functor.Braided.ofChosenFiniteProducts _

noncomputable abbrev testD : CommGrp Cat.{0,0} :=
  typeToCat.mapCommGrp.obj (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of H))

lemma mult_test (x y : testD.X) :
    (mult testD).obj (x,y) = ⟨(x.as : H) * (y.as : H)⟩ := by
  let T := CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of H)
  let F := typeToCat.{0}
  change ((pairLift testD.X ≫
    Functor.LaxMonoidal.μ F T.X T.X ≫ F.map μ[T.X]).toFunctor.obj (x,y)) = _
  let L : Cat.of (Discrete H × Discrete H) ⟶ F.obj (T.X ⊗ T.X) :=
    { toFunctor := { obj := fun z => ⟨(z.1.as,z.2.as)⟩
                     map := fun f => Discrete.eqToHom (Prod.ext (Discrete.eq_of_hom f.1)
                       (Discrete.eq_of_hom f.2))
                     map_id := fun _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
                     map_comp := fun _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _ } }
  let l : Cat.of (Discrete H × Discrete H) ⟶ F.obj T.X ⊗ F.obj T.X :=
    pairLift (F.obj T.X)
  have hL : l ≫ Functor.LaxMonoidal.μ F T.X T.X = L := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ F T.X T.X)).mp
    rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · erw [pairLift_fst, Category.assoc, Functor.OplaxMonoidal.δ_fst]
      apply Cat.Hom.ext
      exact CategoryTheory.Functor.ext (fun _ => rfl)
        (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)
    · erw [pairLift_snd, Category.assoc, Functor.OplaxMonoidal.δ_snd]
      apply Cat.Hom.ext
      exact CategoryTheory.Functor.ext (fun _ => rfl)
        (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)
  have he := congrArg (fun k : Cat.of (Discrete H × Discrete H) ⟶ F.obj (T.X ⊗ T.X) =>
    k ≫ F.map μ[T.X]) hL
  exact objEq he (x,y)

noncomputable def witness : G × G ⥤ testD.X where
  obj z := ⟨if z.1.1.as && z.2.1.as then (Multiplicative.ofAdd (1 : ZMod 2) : H) else (1 : H)⟩
  map f := Discrete.eqToHom (by rw [Discrete.eq_of_hom f.1.1, Discrete.eq_of_hom f.2.1])
  map_id _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  map_comp _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

end OMA.P_mo_429599

open OMA.P_mo_429599

theorem OMA.solution : type_of% @OMA.S_mo_429599.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨(𝟙 x.1, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
    intro h
    have h' : (Multiplicative.ofAdd (1 : ZMod 2) : H) = 1 := congrArg Prod.snd h
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : H) ≠ 1) h'
  · intros
    rfl
  · intro A B p q unitProduct unit universal ⟨hp⟩ ⟨hq⟩ full
    let a (i j : Bool) := unitProduct.obj (point i,point j)
    let x := (mult A).obj (a false false,a true true)
    let y := (mult A).obj (a false true,a true false)
    let b (i : Bool) := unit.obj (point i)
    have P (i j : Bool) : (U.map p).toFunctor.obj (a i j) ≅ b i :=
      hp.app (point i,point j)
    have Q (i j : Bool) : (U.map q).toFunctor.obj (a i j) ≅ b j :=
      hq.app (point i,point j)
    have Pxy : (U.map p).toFunctor.obj x ⟶ (U.map p).toFunctor.obj y := by
      dsimp only [x,y]
      rw [mult_map, mult_map]
      exact ((mult B).mapIso ((P false false).prod (P true true))).hom ≫
        ((mult B).mapIso ((P false true).prod (P true false))).inv
    have Qxy : (U.map q).toFunctor.obj x ⟶ (U.map q).toFunctor.obj y := by
      dsimp only [x,y]
      rw [mult_map, mult_map]
      exact ((mult B).mapIso ((Q false false).prod (Q true true))).hom ≫
        eqToHom (mult_comm B (b false) (b true)) ≫
        ((mult B).mapIso ((Q false true).prod (Q true false))).inv
    letI := full
    let g : x ⟶ y := (comparison p q).preimage (Pxy,Qxy)
    obtain ⟨u, ⟨hu⟩⟩ := universal testD witness
    have W (i j : Bool) : (U.map u).toFunctor.obj (a i j) = witness.obj (point i,point j) :=
      Discrete.ext (Discrete.eq_of_hom (hu.hom.app (point i,point j)))
    have h := Discrete.eq_of_hom ((U.map u).toFunctor.map g)
    change ((U.map u).toFunctor.obj x).as = ((U.map u).toFunctor.obj y).as at h
    dsimp only [x,y] at h
    rw [mult_map, mult_map, W, W, W, W] at h
    have h₁ := congrArg Discrete.as (mult_test (witness.obj (point false,point false))
      (witness.obj (point true,point true)))
    have h₂ := congrArg Discrete.as (mult_test (witness.obj (point false,point true))
      (witness.obj (point true,point false)))
    have hh := h₁.symm.trans (h.trans h₂)
    change (1 : H) * (Multiplicative.ofAdd (1 : ZMod 2) : H) = 1 * 1 at hh
    exact (by decide : ¬ ((1 : H) * (Multiplicative.ofAdd (1 : ZMod 2) : H) = 1 * 1)) hh
