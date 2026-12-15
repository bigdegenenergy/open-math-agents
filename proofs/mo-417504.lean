import OMAStatements.S_mo_417504
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

open CategoryTheory CategoryTheory.Limits OMA.S_mo_417504

namespace OMA.P_mo_417504

lemma functor_eq_naturality {C D : Type} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ eqToHom (congrArg (fun K : C ⥤ D => K.obj Y) h) =
      eqToHom (congrArg (fun K : C ⥤ D => K.obj X) h) ≫ G.map f := by
  cases h
  simp

section StrictBicategories

lemma natTrans_eqToHom_app {C D : Type} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (h : F = G) (X : C) :
    (eqToHom h : F ⟶ G).app X = eqToHom (congrArg (fun K : C ⥤ D => K.obj X) h) := by
  cases h
  rfl

lemma mkStrictBicategory
    {Obj : Type 1}
    (catObj : Obj → Type)
    [∀ A, Category.{0} (catObj A)]
    (Hom : Obj → Obj → Type)
    (toFunc : ∀ {A B : Obj}, Hom A B → catObj A ⥤ catObj B)
    (idHom : ∀ A : Obj, Hom A A)
    (compHom : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C)
    (toFunc_id : ∀ A : Obj, toFunc (idHom A) = 𝟭 (catObj A))
    (toFunc_comp : ∀ {A B C : Obj} (f : Hom A B) (g : Hom B C),
      toFunc (compHom f g) = toFunc f ⋙ toFunc g)
    (id_comp_hom : ∀ {A B : Obj} (f : Hom A B), compHom (idHom A) f = f)
    (comp_id_hom : ∀ {A B : Obj} (f : Hom A B), compHom f (idHom B) = f)
    (assoc_hom : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
      compHom (compHom f g) h = compHom f (compHom g h)) :
    ∃ B : Bicategory.{0, 0} Obj,
      (∀ A B' : Obj, B.Hom A B' = Hom A B') ∧ @Bicategory.Strict Obj B := by
  let homCat : ∀ A B : Obj, Category.{0} (Hom A B) := fun A B =>
    { Hom := fun f g => toFunc f ⟶ toFunc g
      id := fun f => 𝟙 (toFunc f)
      comp := fun α β => α ≫ β
      id_comp := fun α => Category.id_comp α
      comp_id := fun α => Category.comp_id α
      assoc := fun α β γ => Category.assoc α β γ }
  have eqToIso_homCat_hom : ∀ {A B : Obj} {f g : Hom A B} (h : f = g),
      (@eqToIso (Hom A B) (homCat A B) f g h).hom = eqToHom (congrArg toFunc h) := by
    intro A B f g h
    cases h
    rfl
  have eqToIso_homCat_inv : ∀ {A B : Obj} {f g : Hom A B} (h : f = g),
      (@eqToIso (Hom A B) (homCat A B) f g h).inv = eqToHom (congrArg toFunc h.symm) := by
    intro A B f g h
    cases h
    rfl
  have whiskerLeft_eqToHom_aux : ∀ {a b c : Obj} (f : Hom a b) {g h : Hom b c}
      (e : g = h),
      eqToHom (toFunc_comp f g) ≫
        Functor.whiskerLeft (toFunc f) (eqToHom (congrArg toFunc e)) ≫
          eqToHom (toFunc_comp f h).symm =
        eqToHom (congrArg toFunc (congrArg (compHom f) e)) := by
    intro a b c f g h e
    cases e
    dsimp
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  have whiskerRight_eqToHom_aux : ∀ {a b c : Obj} {f g : Hom a b} (e : f = g)
      (h : Hom b c),
      eqToHom (toFunc_comp f h) ≫
        Functor.whiskerRight (eqToHom (congrArg toFunc e)) (toFunc h) ≫
          eqToHom (toFunc_comp g h).symm =
        eqToHom (congrArg toFunc (congrArg (fun x => compHom x h) e)) := by
    intro a b c f g e h
    cases e
    dsimp
    rw [Functor.whiskerRight_id', Category.id_comp, eqToHom_trans, eqToHom_refl]
  let B : Bicategory.{0, 0} Obj :=
    { Hom := Hom
      id := idHom
      comp := compHom
      homCategory := homCat
      whiskerLeft := fun {a b c} f {g h} η =>
        show toFunc (compHom f g) ⟶ toFunc (compHom f h) from
          eqToHom (toFunc_comp f g) ≫ Functor.whiskerLeft (toFunc f) η ≫
            eqToHom (toFunc_comp f h).symm
      whiskerRight := fun {a b c} {f g} η h =>
        show toFunc (compHom f h) ⟶ toFunc (compHom g h) from
          eqToHom (toFunc_comp f h) ≫ Functor.whiskerRight η (toFunc h) ≫
            eqToHom (toFunc_comp g h).symm
      associator := fun f g h => @eqToIso (Hom _ _) (homCat _ _) _ _ (assoc_hom f g h)
      leftUnitor := fun f => @eqToIso (Hom _ _) (homCat _ _) _ _ (id_comp_hom f)
      rightUnitor := fun f => @eqToIso (Hom _ _) (homCat _ _) _ _ (comp_id_hom f)
      whiskerLeft_id := by
        intro a b c f g
        change eqToHom (toFunc_comp f g) ≫
          Functor.whiskerLeft (toFunc f) (𝟙 (toFunc g)) ≫
            eqToHom (toFunc_comp f g).symm = 𝟙 (toFunc (compHom f g))
        rw [Functor.whiskerLeft_id', Category.id_comp, eqToHom_trans, eqToHom_refl]
      whiskerLeft_comp := by
        intro a b c f g h i η θ
        change eqToHom (toFunc_comp f g) ≫
          Functor.whiskerLeft (toFunc f) (η ≫ θ) ≫
            eqToHom (toFunc_comp f i).symm =
          (eqToHom (toFunc_comp f g) ≫ Functor.whiskerLeft (toFunc f) η ≫
            eqToHom (toFunc_comp f h).symm) ≫
          (eqToHom (toFunc_comp f h) ≫ Functor.whiskerLeft (toFunc f) θ ≫
            eqToHom (toFunc_comp f i).symm)
        rw [Functor.whiskerLeft_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      id_whiskerLeft := by
        intro a b f g η
        change (show toFunc (compHom (idHom a) f) ⟶ toFunc (compHom (idHom a) g) from
            eqToHom (toFunc_comp (idHom a) f) ≫
              Functor.whiskerLeft (toFunc (idHom a)) η ≫
                eqToHom (toFunc_comp (idHom a) g).symm) =
          (show toFunc (compHom (idHom a) f) ⟶ toFunc f from
              (@eqToIso _ (homCat _ _) _ _ (id_comp_hom f)).hom) ≫ η ≫
            (@eqToIso _ (homCat _ _) _ _ (id_comp_hom g)).inv
        rw [eqToIso_homCat_hom, eqToIso_homCat_inv]
        ext X
        simp only [NatTrans.comp_app, natTrans_eqToHom_app, Functor.whiskerLeft_app]
        have hid : (toFunc (idHom a)).obj X = X := by rw [toFunc_id]; rfl
        have hnat := η.naturality (eqToHom hid)
        have hg_eq : eqToHom (congrArg (fun K : catObj a ⥤ catObj b => K.obj X)
              (toFunc_comp (idHom a) g).symm) =
            (toFunc g).map (eqToHom hid) ≫
              eqToHom (congrArg (fun K : catObj a ⥤ catObj b => K.obj X)
                (congrArg toFunc (id_comp_hom g).symm)) := by
          simp only [eqToHom_map, eqToHom_trans]
        have hf_eq : eqToHom (congrArg (fun K : catObj a ⥤ catObj b => K.obj X)
              (toFunc_comp (idHom a) f)) ≫
            (toFunc f).map (eqToHom hid) =
            eqToHom (congrArg (fun K : catObj a ⥤ catObj b => K.obj X)
              (congrArg toFunc (id_comp_hom f))) := by
          simp only [eqToHom_map, eqToHom_trans]
        rw [hg_eq, ← Category.assoc (η.app _), ← hnat, Category.assoc ((toFunc f).map (eqToHom hid)),
          ← Category.assoc (eqToHom _), hf_eq]
      comp_whiskerLeft := by
        intro a b c d f g h h' η
        change (show toFunc (compHom (compHom f g) h) ⟶ toFunc (compHom (compHom f g) h') from
            eqToHom (toFunc_comp (compHom f g) h) ≫
              Functor.whiskerLeft (toFunc (compHom f g)) η ≫
                eqToHom (toFunc_comp (compHom f g) h').symm) =
          (show toFunc (compHom (compHom f g) h) ⟶ toFunc (compHom f (compHom g h)) from
              (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g h)).hom) ≫
            (show toFunc (compHom f (compHom g h)) ⟶ toFunc (compHom f (compHom g h')) from
              eqToHom (toFunc_comp f (compHom g h)) ≫
                Functor.whiskerLeft (toFunc f) (show toFunc (compHom g h) ⟶ toFunc (compHom g h') from
                  eqToHom (toFunc_comp g h) ≫
                    Functor.whiskerLeft (toFunc g) η ≫ eqToHom (toFunc_comp g h').symm) ≫
                eqToHom (toFunc_comp f (compHom g h')).symm) ≫
            (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g h')).inv
        rw [eqToIso_homCat_hom, eqToIso_homCat_inv]
        ext X
        simp only [NatTrans.comp_app, natTrans_eqToHom_app, Functor.whiskerLeft_app,
          Functor.comp_obj, Functor.map_comp, Category.assoc]
        simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        have hobj : (toFunc (compHom f g)).obj X = (toFunc g).obj ((toFunc f).obj X) := by
          rw [toFunc_comp]; rfl
        have hnat := η.naturality (eqToHom hobj)
        have hh'_eq : eqToHom (congrArg (fun K : catObj a ⥤ catObj d => K.obj X)
              (toFunc_comp (compHom f g) h').symm) =
            (toFunc h').map (eqToHom hobj) ≫
              eqToHom (by rw [toFunc_comp, toFunc_comp]; rfl :
                (toFunc h').obj ((toFunc g).obj ((toFunc f).obj X)) =
                  (toFunc (compHom (compHom f g) h')).obj X) := by
          simp only [eqToHom_map, eqToHom_trans]
        have hh_eq : eqToHom (congrArg (fun K : catObj a ⥤ catObj d => K.obj X)
              (toFunc_comp (compHom f g) h)) ≫
            (toFunc h).map (eqToHom hobj) =
            eqToHom (by rw [toFunc_comp, toFunc_comp]; rfl :
              (toFunc (compHom (compHom f g) h)).obj X =
                (toFunc h).obj ((toFunc g).obj ((toFunc f).obj X))) := by
          simp only [eqToHom_map, eqToHom_trans]
        rw [hh'_eq, ← Category.assoc (η.app _), ← hnat,
          Category.assoc ((toFunc h).map (eqToHom hobj)), ← Category.assoc (eqToHom _), hh_eq]
      id_whiskerRight := by
        intro a b c f g
        change eqToHom (toFunc_comp f g) ≫
          Functor.whiskerRight (𝟙 (toFunc f)) (toFunc g) ≫
            eqToHom (toFunc_comp f g).symm = 𝟙 (toFunc (compHom f g))
        rw [Functor.whiskerRight_id', Category.id_comp, eqToHom_trans, eqToHom_refl]
      comp_whiskerRight := by
        intro a b c f g h η θ i
        change eqToHom (toFunc_comp f i) ≫
          Functor.whiskerRight (η ≫ θ) (toFunc i) ≫
            eqToHom (toFunc_comp h i).symm =
          (eqToHom (toFunc_comp f i) ≫ Functor.whiskerRight η (toFunc i) ≫
            eqToHom (toFunc_comp g i).symm) ≫
          (eqToHom (toFunc_comp g i) ≫ Functor.whiskerRight θ (toFunc i) ≫
            eqToHom (toFunc_comp h i).symm)
        rw [Functor.whiskerRight_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      whiskerRight_id := by
        intro a b f g η
        change (show toFunc (compHom f (idHom b)) ⟶ toFunc (compHom g (idHom b)) from
            eqToHom (toFunc_comp f (idHom b)) ≫
              Functor.whiskerRight η (toFunc (idHom b)) ≫
                eqToHom (toFunc_comp g (idHom b)).symm) =
          (show toFunc (compHom f (idHom b)) ⟶ toFunc f from
              (@eqToIso _ (homCat _ _) _ _ (comp_id_hom f)).hom) ≫ η ≫
            (@eqToIso _ (homCat _ _) _ _ (comp_id_hom g)).inv
        rw [eqToIso_homCat_hom, eqToIso_homCat_inv]
        ext X
        simp only [NatTrans.comp_app, natTrans_eqToHom_app, Functor.whiskerRight_app]
        have hnat := functor_eq_naturality (toFunc_id b) (η.app X)
        simp only [Functor.id_obj, Functor.id_map] at hnat
        have h1 : (toFunc (idHom b)).map (η.app X) =
            eqToHom (congrArg (fun K : catObj b ⥤ catObj b => K.obj ((toFunc f).obj X)) (toFunc_id b)) ≫
              η.app X ≫
              eqToHom (congrArg (fun K : catObj b ⥤ catObj b => K.obj ((toFunc g).obj X))
                (toFunc_id b).symm) := by
          have h2 := congrArg (· ≫ eqToHom (congrArg (fun K : catObj b ⥤ catObj b =>
            K.obj ((toFunc g).obj X)) (toFunc_id b).symm)) hnat
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
          exact h2
        rw [h1]
        simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      whiskerRight_comp := by
        intro a b c d f f' η g h
        change (show toFunc (compHom f (compHom g h)) ⟶ toFunc (compHom f' (compHom g h)) from
            eqToHom (toFunc_comp f (compHom g h)) ≫
              Functor.whiskerRight η (toFunc (compHom g h)) ≫
                eqToHom (toFunc_comp f' (compHom g h)).symm) =
          (show toFunc (compHom f (compHom g h)) ⟶ toFunc (compHom (compHom f g) h) from
              (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g h)).inv) ≫
            (show toFunc (compHom (compHom f g) h) ⟶ toFunc (compHom (compHom f' g) h) from
              eqToHom (toFunc_comp (compHom f g) h) ≫
                Functor.whiskerRight (show toFunc (compHom f g) ⟶ toFunc (compHom f' g) from
                  eqToHom (toFunc_comp f g) ≫
                    Functor.whiskerRight η (toFunc g) ≫ eqToHom (toFunc_comp f' g).symm) (toFunc h) ≫
                eqToHom (toFunc_comp (compHom f' g) h).symm) ≫
            (@eqToIso _ (homCat _ _) _ _ (assoc_hom f' g h)).hom
        rw [eqToIso_homCat_hom, eqToIso_homCat_inv]
        ext X
        simp only [NatTrans.comp_app, natTrans_eqToHom_app, Functor.whiskerRight_app,
          Functor.comp_obj, Functor.map_comp, Category.assoc]
        have hnat := functor_eq_naturality (toFunc_comp g h) (η.app X)
        simp only [Functor.comp_obj, Functor.comp_map] at hnat
        have hmap : (toFunc (compHom g h)).map (η.app X) =
            eqToHom (congrArg (fun K : catObj b ⥤ catObj d => K.obj ((toFunc f).obj X))
              (toFunc_comp g h)) ≫
              (toFunc h).map ((toFunc g).map (η.app X)) ≫
              eqToHom (congrArg (fun K : catObj b ⥤ catObj d => K.obj ((toFunc f').obj X))
                (toFunc_comp g h).symm) := by
          have h1 := congrArg (· ≫ eqToHom (congrArg (fun K : catObj b ⥤ catObj d =>
            K.obj ((toFunc f').obj X)) (toFunc_comp g h).symm)) hnat
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1
          exact h1
        rw [hmap]
        simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      whisker_assoc := by
        intro a b c d f g g' η h
        change (show toFunc (compHom (compHom f g) h) ⟶ toFunc (compHom (compHom f g') h) from
            eqToHom (toFunc_comp (compHom f g) h) ≫
              Functor.whiskerRight (show toFunc (compHom f g) ⟶ toFunc (compHom f g') from
                eqToHom (toFunc_comp f g) ≫
                  Functor.whiskerLeft (toFunc f) η ≫ eqToHom (toFunc_comp f g').symm) (toFunc h) ≫
                eqToHom (toFunc_comp (compHom f g') h).symm) =
          (show toFunc (compHom (compHom f g) h) ⟶ toFunc (compHom f (compHom g h)) from
              (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g h)).hom) ≫
            (show toFunc (compHom f (compHom g h)) ⟶ toFunc (compHom f (compHom g' h)) from
              eqToHom (toFunc_comp f (compHom g h)) ≫
                Functor.whiskerLeft (toFunc f) (show toFunc (compHom g h) ⟶ toFunc (compHom g' h) from
                  eqToHom (toFunc_comp g h) ≫
                    Functor.whiskerRight η (toFunc h) ≫ eqToHom (toFunc_comp g' h).symm) ≫
                eqToHom (toFunc_comp f (compHom g' h)).symm) ≫
            (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g' h)).inv
        rw [eqToIso_homCat_hom, eqToIso_homCat_inv]
        ext X
        simp only [NatTrans.comp_app, natTrans_eqToHom_app, Functor.whiskerRight_app,
          Functor.whiskerLeft_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
        simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      whisker_exchange := by
        intro a b c f g h i η θ
        change (eqToHom (toFunc_comp f h) ≫ Functor.whiskerLeft (toFunc f) θ ≫
            eqToHom (toFunc_comp f i).symm) ≫
          (eqToHom (toFunc_comp f i) ≫ Functor.whiskerRight η (toFunc i) ≫
            eqToHom (toFunc_comp g i).symm) =
          (eqToHom (toFunc_comp f h) ≫ Functor.whiskerRight η (toFunc h) ≫
            eqToHom (toFunc_comp g h).symm) ≫
          (eqToHom (toFunc_comp g h) ≫ Functor.whiskerLeft (toFunc g) θ ≫
            eqToHom (toFunc_comp g i).symm)
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        congr 1
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        ext X
        simp [θ.naturality]
      pentagon := by
        intro a b c d e f g h i
        change (eqToHom (toFunc_comp (compHom (compHom f g) h) i) ≫
            Functor.whiskerRight (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g h)).hom (toFunc i) ≫
              eqToHom (toFunc_comp (compHom f (compHom g h)) i).symm) ≫
          (@eqToIso _ (homCat _ _) _ _ (assoc_hom f (compHom g h) i)).hom ≫
          (eqToHom (toFunc_comp f (compHom (compHom g h) i)) ≫
            Functor.whiskerLeft (toFunc f)
              (@eqToIso _ (homCat _ _) _ _ (assoc_hom g h i)).hom ≫
              eqToHom (toFunc_comp f (compHom g (compHom h i))).symm) =
          (show toFunc (compHom (compHom (compHom f g) h) i) ⟶
                toFunc (compHom (compHom f g) (compHom h i)) from
              (@eqToIso _ (homCat _ _) _ _ (assoc_hom (compHom f g) h i)).hom) ≫
            (@eqToIso _ (homCat _ _) _ _ (assoc_hom f g (compHom h i))).hom
        simp only [eqToIso_homCat_hom]
        rw [whiskerRight_eqToHom_aux (assoc_hom f g h) i,
          whiskerLeft_eqToHom_aux f (assoc_hom g h i)]
        simp only [eqToHom_trans]
      triangle := by
        intro a b c f g
        change (show toFunc (compHom (compHom f (idHom b)) g) ⟶
              toFunc (compHom f (compHom (idHom b) g)) from
            (@eqToIso _ (homCat _ _) _ _ (assoc_hom f (idHom b) g)).hom) ≫
          (show toFunc (compHom f (compHom (idHom b) g)) ⟶ toFunc (compHom f g) from
            eqToHom (toFunc_comp f (compHom (idHom b) g)) ≫
              Functor.whiskerLeft (toFunc f)
                (@eqToIso _ (homCat _ _) _ _ (id_comp_hom g)).hom ≫
                eqToHom (toFunc_comp f g).symm) =
          (show toFunc (compHom (compHom f (idHom b)) g) ⟶ toFunc (compHom f g) from
            eqToHom (toFunc_comp (compHom f (idHom b)) g) ≫
              Functor.whiskerRight (@eqToIso _ (homCat _ _) _ _ (comp_id_hom f)).hom (toFunc g) ≫
                eqToHom (toFunc_comp f g).symm)
        simp only [eqToIso_homCat_hom]
        rw [whiskerLeft_eqToHom_aux f (id_comp_hom g), whiskerRight_eqToHom_aux (comp_id_hom f) g]
        exact eqToHom_trans _ _ }
  refine ⟨B, fun _ _ => rfl, ?_⟩
  exact
    { id_comp := id_comp_hom
      comp_id := comp_id_hom
      assoc := assoc_hom
      leftUnitor_eqToIso := fun f => rfl
      rightUnitor_eqToIso := fun f => rfl
      associator_eqToIso := fun f g h => rfl }

lemma part1 :
    ∃ B : Bicategory.{0, 0} AbelianCat,
      (∀ A B' : AbelianCat, B.Hom A B' = ExactFunctor A B') ∧
      @Bicategory.Strict AbelianCat B :=
  mkStrictBicategory
    (fun A => A.obj)
    ExactFunctor
    (fun f => f.functor)
    (fun A => ⟨𝟭 A.obj, inferInstance, inferInstance⟩)
    (fun f g =>
      ⟨f.functor ⋙ g.functor,
        @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ f.presFinLim g.presFinLim,
        @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ f.presFinColim g.presFinColim⟩)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun f => by cases f; rfl)
    (fun f => by cases f; rfl)
    (fun _ _ _ => rfl)

lemma part2 :
    ∃ B3 : Bicategory.{0, 0} AB3Cat,
      (∀ A B' : AB3Cat, B3.Hom A B' = AB3Functor A B') ∧
      @Bicategory.Strict AB3Cat B3 :=
  mkStrictBicategory
    (fun A => A.toAbelian.obj)
    AB3Functor
    (fun f => f.functor)
    (fun A => ⟨⟨𝟭 A.toAbelian.obj, inferInstance, inferInstance⟩, fun _ => inferInstance⟩)
    (fun f g =>
      ⟨⟨f.functor ⋙ g.functor,
        @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ f.presFinLim g.presFinLim,
        @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ f.presFinColim g.presFinColim⟩,
        fun J => by have := f.presCoprod J; have := g.presCoprod J; infer_instance⟩)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun f => by cases f with | mk e _ => cases e; rfl)
    (fun f => by cases f with | mk e _ => cases e; rfl)
    (fun _ _ _ => rfl)

lemma part3 :
    ∃ B4 : Bicategory.{0, 0} AB4Cat,
      (∀ A B' : AB4Cat, B4.Hom A B' = AB3Functor A.toAB3 B'.toAB3) ∧
      @Bicategory.Strict AB4Cat B4 :=
  mkStrictBicategory
    (fun A : AB4Cat => A.toAB3.toAbelian.obj)
    (fun A B : AB4Cat => AB3Functor A.toAB3 B.toAB3)
    (fun f => f.functor)
    (fun A : AB4Cat => ⟨⟨𝟭 A.toAB3.toAbelian.obj, inferInstance, inferInstance⟩, fun _ => inferInstance⟩)
    (fun f g =>
      ⟨⟨f.functor ⋙ g.functor,
        @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ f.presFinLim g.presFinLim,
        @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ f.presFinColim g.presFinColim⟩,
        fun J => by have := f.presCoprod J; have := g.presCoprod J; infer_instance⟩)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun f => by cases f with | mk e _ => cases e; rfl)
    (fun f => by cases f with | mk e _ => cases e; rfl)
    (fun _ _ _ => rfl)

end StrictBicategories

section PsLimSection

lemma psLimHom_ext {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {X Y : PsLimObj D} {f g : PsLimHom X Y} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  congr 1
  funext i
  exact h i

instance psLimCat {I : Type} [Category.{0} I] (D : AbelianDiagram I) : Category.{0} (PsLimObj D) where
  Hom := PsLimHom
  id X := { app := fun i => 𝟙 (X.obj i), comm := fun u => by simp }
  comp f g :=
    { app := fun i => f.app i ≫ g.app i
      comm := fun {i j} u => by
        simp only [Functor.map_comp, Category.assoc]
        rw [g.comm u, ← Category.assoc, f.comm u, Category.assoc] }
  id_comp f := psLimHom_ext fun i => Category.id_comp (f.app i)
  comp_id f := psLimHom_ext fun i => Category.comp_id (f.app i)
  assoc f g h := psLimHom_ext fun i => Category.assoc (f.app i) (g.app i) (h.app i)

def psLimProj {I : Type} [Category.{0} I] (D : AbelianDiagram I) (i : I) :
    @Functor (PsLimObj D) (psLimCat D) (D.obj i).obj (D.obj i).cat where
  obj X := X.obj i
  map f := f.app i
  map_id _ := rfl
  map_comp _ _ := rfl

lemma exactFunctor_presZero {A B : AbelianCat} (F : ExactFunctor A B) :
    F.functor.PreservesZeroMorphisms := by
  have : PreservesFiniteLimits F.functor := F.presFinLim
  have : PreservesLimit (Functor.empty.{0} A.obj) F.functor := inferInstance
  exact Functor.preservesZeroMorphisms_of_preserves_terminal_object

lemma exactFunctor_additive {A B : AbelianCat} (F : ExactFunctor A B) :
    F.functor.Additive := by
  have : PreservesFiniteLimits F.functor := F.presFinLim
  have : F.functor.PreservesZeroMorphisms := exactFunctor_presZero F
  have : PreservesLimitsOfShape (Discrete WalkingPair) F.functor := inferInstance
  exact Functor.additive_of_preserves_binary_products F.functor

noncomputable def psLimHomAddCommGroup {I : Type} [Category.{0} I] (D : AbelianDiagram I)
    (X Y : PsLimObj D) : AddCommGroup (PsLimHom X Y) :=
  let zeroHom : PsLimHom X Y :=
    { app := fun _ => 0
      comm := fun {i j} u => by
        have : (D.map u).functor.PreservesZeroMorphisms := exactFunctor_presZero (D.map u)
        simp }
  let addHom (f g : PsLimHom X Y) : PsLimHom X Y :=
    { app := fun i => f.app i + g.app i
      comm := fun {i j} u => by
        have : (D.map u).functor.Additive := exactFunctor_additive (D.map u)
        simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, f.comm, g.comm] }
  let negHom (f : PsLimHom X Y) : PsLimHom X Y :=
    { app := fun i => -f.app i
      comm := fun {i j} u => by
        have : (D.map u).functor.Additive := exactFunctor_additive (D.map u)
        simp [f.comm] }
  let subHom (f g : PsLimHom X Y) : PsLimHom X Y :=
    { app := fun i => f.app i - g.app i
      comm := fun {i j} u => by
        have : (D.map u).functor.Additive := exactFunctor_additive (D.map u)
        simp only [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, f.comm, g.comm] }
  letI : Zero (PsLimHom X Y) := ⟨zeroHom⟩
  letI : Add (PsLimHom X Y) := ⟨addHom⟩
  letI : Neg (PsLimHom X Y) := ⟨negHom⟩
  { add := addHom
    add_assoc := fun f g h => psLimHom_ext fun i => add_assoc (f.app i) (g.app i) (h.app i)
    zero := zeroHom
    zero_add := fun f => psLimHom_ext fun i => zero_add (f.app i)
    add_zero := fun f => psLimHom_ext fun i => add_zero (f.app i)
    neg := negHom
    sub := subHom
    sub_eq_add_neg := fun f g => psLimHom_ext fun i => sub_eq_add_neg (f.app i) (g.app i)
    neg_add_cancel := fun f => psLimHom_ext fun i => neg_add_cancel (f.app i)
    add_comm := fun f g => psLimHom_ext fun i => add_comm (f.app i) (g.app i)
    nsmul := nsmulRec
    zsmul := zsmulRec }

noncomputable def psLimPreadditive {I : Type} [Category.{0} I] (D : AbelianDiagram I) :
    @Preadditive (PsLimObj D) (psLimCat D) where
  homGroup := psLimHomAddCommGroup D
  add_comp _ _ _ f g h := psLimHom_ext fun i => Preadditive.add_comp _ _ _ (f.app i) (g.app i) (h.app i)
  comp_add _ _ _ f g h := psLimHom_ext fun i => Preadditive.comp_add _ _ _ (f.app i) (g.app i) (h.app i)

noncomputable def psLimDiagIso {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J]
    (F : @Functor J _ (PsLimObj D) (psLimCat D)) {i j : I} (u : i ⟶ j) :
    (F ⋙ psLimProj D i) ⋙ (D.map u).functor ≅ F ⋙ psLimProj D j :=
  @NatIso.ofComponents J _ (D.obj j).obj (D.obj j).cat
    ((F ⋙ psLimProj D i) ⋙ (D.map u).functor) (F ⋙ psLimProj D j)
    (fun k => (F.obj k).iso u)
    (fun {k₁ k₂} m => (F.map m).comm u)

noncomputable def psLimLimitTransformed {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : @Functor J _ (PsLimObj D) (psLimCat D)) {i j : I} (u : i ⟶ j) :
    Cone (F ⋙ psLimProj D j) :=
  (Cone.postcompose (psLimDiagIso F u).hom).obj
    ((D.map u).functor.mapCone (limit.cone (F ⋙ psLimProj D i)))

noncomputable def psLimLimitTransformedIsLimit {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : @Functor J _ (PsLimObj D) (psLimCat D)) {i j : I} (u : i ⟶ j) :
    IsLimit (psLimLimitTransformed F u) := by
  have : PreservesFiniteLimits (D.map u).functor := (D.map u).presFinLim
  exact (IsLimit.postcomposeHomEquiv (psLimDiagIso F u) _).symm
    (isLimitOfPreserves (D.map u).functor (limit.isLimit (F ⋙ psLimProj D i)))

noncomputable def psLimLimitIso {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : @Functor J _ (PsLimObj D) (psLimCat D)) {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (limit (F ⋙ psLimProj D i)) ≅ limit (F ⋙ psLimProj D j) :=
  (psLimLimitTransformedIsLimit F u).conePointUniqueUpToIso (limit.isLimit (F ⋙ psLimProj D j))

lemma psLimLimitIso_hom_π {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : @Functor J _ (PsLimObj D) (psLimCat D)) {i j : I} (u : i ⟶ j) (k : J) :
    (psLimLimitIso F u).hom ≫ limit.π (F ⋙ psLimProj D j) k =
      (D.map u).functor.map (limit.π (F ⋙ psLimProj D i) k) ≫ ((F.obj k).iso u).hom := by
  exact (psLimLimitTransformedIsLimit F u).conePointUniqueUpToIso_hom_comp
    (limit.isLimit (F ⋙ psLimProj D j)) k

noncomputable def psLimLimitObj {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) : PsLimObj D where
  obj i := limit (F ⋙ psLimProj D i)
  iso u := psLimLimitIso F u
  iso_id i := by
    apply limit.hom_ext
    intro k
    have h1 := psLimLimitIso_hom_π F (𝟙 i) k
    have h2 : (D.map (𝟙 i)).functor.map (limit.π (F ⋙ psLimProj D i) k) ≫
        ((F.obj k).iso (𝟙 i)).hom =
        (D.map (𝟙 i)).functor.map (limit.π (F ⋙ psLimProj D i) k) ≫
          eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj i).obj =>
            K.obj ((F.obj k).obj i)) (D.map_id i)) :=
      congrArg _ ((F.obj k).iso_id i)
    have hnat : (D.map (𝟙 i)).functor.map (limit.π (F ⋙ psLimProj D i) k) ≫
        eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj i).obj =>
          K.obj ((F.obj k).obj i)) (D.map_id i)) =
        eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj i).obj =>
          K.obj (limit (F ⋙ psLimProj D i))) (D.map_id i)) ≫
          limit.π (F ⋙ psLimProj D i) k :=
      functor_eq_naturality (D.map_id i) (limit.π (F ⋙ psLimProj D i) k)
    exact h1.trans (h2.trans hnat)
  iso_comp {i j k} u v := by
    apply limit.hom_ext
    intro x
    let fι := limit.π (F ⋙ psLimProj D i) x
    let gι := limit.π (F ⋙ psLimProj D j) x
    let hι := limit.π (F ⋙ psLimProj D k) x
    let E_x := eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj k).obj =>
      K.obj ((F.obj x).obj i)) (D.map_comp u v))
    let E_L := eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj k).obj =>
      K.obj (limit (F ⋙ psLimProj D i))) (D.map_comp u v))
    let Pu := (psLimLimitIso F u).hom
    let Pv := (psLimLimitIso F v).hom
    let Xu := ((F.obj x).iso u).hom
    let Xv := ((F.obj x).iso v).hom
    let Fv := (D.map v).functor
    let Fu := (D.map u).functor
    have h1 := psLimLimitIso_hom_π F (u ≫ v) x
    have h2 : (D.map (u ≫ v)).functor.map fι ≫ ((F.obj x).iso (u ≫ v)).hom =
        ((D.map (u ≫ v)).functor.map fι ≫ E_x) ≫ Fv.map Xu ≫ Xv :=
      (congrArg ((D.map (u ≫ v)).functor.map fι ≫ ·) ((F.obj x).iso_comp u v)).trans
        (Category.assoc _ _ _).symm
    have hnat : (D.map (u ≫ v)).functor.map fι ≫ E_x = E_L ≫ Fv.map (Fu.map fι) :=
      functor_eq_naturality (D.map_comp u v) fι
    have hu : Fv.map Pu ≫ Fv.map gι = Fv.map (Fu.map fι) ≫ Fv.map Xu :=
      (Fv.map_comp Pu gι).symm.trans
        ((congrArg Fv.map (psLimLimitIso_hom_π F u x)).trans (Fv.map_comp (Fu.map fι) Xu))
    have hv : Pv ≫ hι = Fv.map gι ≫ Xv := psLimLimitIso_hom_π F v x
    have s1 : ((D.map (u ≫ v)).functor.map fι ≫ E_x) ≫ Fv.map Xu ≫ Xv =
        (E_L ≫ Fv.map (Fu.map fι)) ≫ Fv.map Xu ≫ Xv :=
      congrArg (· ≫ Fv.map Xu ≫ Xv) hnat
    have s2 : (E_L ≫ Fv.map (Fu.map fι)) ≫ Fv.map Xu ≫ Xv =
        E_L ≫ (Fv.map (Fu.map fι) ≫ Fv.map Xu) ≫ Xv :=
      (Category.assoc E_L (Fv.map (Fu.map fι)) (Fv.map Xu ≫ Xv)).trans
        (congrArg (E_L ≫ ·) (Category.assoc (Fv.map (Fu.map fι)) (Fv.map Xu) Xv).symm)
    have s3 : E_L ≫ (Fv.map (Fu.map fι) ≫ Fv.map Xu) ≫ Xv =
        E_L ≫ (Fv.map Pu ≫ Fv.map gι) ≫ Xv :=
      congrArg (E_L ≫ · ≫ Xv) hu.symm
    have s4 : E_L ≫ (Fv.map Pu ≫ Fv.map gι) ≫ Xv = E_L ≫ Fv.map Pu ≫ Fv.map gι ≫ Xv :=
      congrArg (E_L ≫ ·) (Category.assoc (Fv.map Pu) (Fv.map gι) Xv)
    have s5 : E_L ≫ Fv.map Pu ≫ Fv.map gι ≫ Xv = E_L ≫ Fv.map Pu ≫ Pv ≫ hι :=
      congrArg (E_L ≫ Fv.map Pu ≫ ·) hv.symm
    have s6 : E_L ≫ Fv.map Pu ≫ Pv ≫ hι = (E_L ≫ Fv.map Pu ≫ Pv) ≫ hι :=
      (congrArg (E_L ≫ ·) (Category.assoc (Fv.map Pu) Pv hι).symm).trans
        (Category.assoc E_L (Fv.map Pu ≫ Pv) hι).symm
    exact h1.trans (h2.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))))

noncomputable def psLimLimitCone {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : @Functor J _ (PsLimObj D) (psLimCat D)) :
    @Cone J _ (PsLimObj D) (psLimCat D) F where
  pt := psLimLimitObj F
  π :=
    { app := fun k =>
        { app := fun i => limit.π (F ⋙ psLimProj D i) k
          comm := fun u => (psLimLimitIso_hom_π F u k).symm }
      naturality := fun {k₁ k₂} m => by
        apply psLimHom_ext
        intro i
        change 𝟙 _ ≫ limit.π (F ⋙ psLimProj D i) k₂ =
          limit.π (F ⋙ psLimProj D i) k₁ ≫ (F.map m).app i
        rw [Category.id_comp]
        exact (limit.w (F ⋙ psLimProj D i) m).symm }

noncomputable def psLimLimitIsLimit {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) :
    IsLimit (psLimLimitCone F) where
  lift s :=
    let lift_app : ∀ k : I, s.pt.obj k ⟶ limit (F ⋙ psLimProj D k) := fun k =>
      limit.lift (F ⋙ psLimProj D k) ((psLimProj D k).mapCone s)
    have hfac : ∀ k : I, ∀ x : J,
        lift_app k ≫ limit.π (F ⋙ psLimProj D k) x = (s.π.app x).app k := fun k x =>
      limit.lift_π ((psLimProj D k).mapCone s) x
    { app := lift_app
      comm := fun {i j} u => by
        apply limit.hom_ext
        intro x
        have h1 : ((D.map u).functor.map (lift_app i) ≫ (psLimLimitIso F u).hom) ≫
            limit.π (F ⋙ psLimProj D j) x =
            (D.map u).functor.map ((s.π.app x).app i) ≫ ((F.obj x).iso u).hom :=
          (Category.assoc _ _ _).trans
            ((congrArg ((D.map u).functor.map (lift_app i) ≫ ·) (psLimLimitIso_hom_π F u x)).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ ((F.obj x).iso u).hom)
                  (((D.map u).functor.map_comp _ _).symm.trans
                    (congrArg (D.map u).functor.map (hfac i x))))))
        have h2 : (D.map u).functor.map ((s.π.app x).app i) ≫ ((F.obj x).iso u).hom =
            (s.pt.iso u).hom ≫ (s.π.app x).app j := (s.π.app x).comm u
        have h3 : (s.pt.iso u).hom ≫ (s.π.app x).app j =
            ((s.pt.iso u).hom ≫ lift_app j) ≫ limit.π (F ⋙ psLimProj D j) x :=
          (congrArg ((s.pt.iso u).hom ≫ ·) (hfac j x).symm).trans (Category.assoc _ _ _).symm
        exact h1.trans (h2.trans h3) }
  fac s k := by
    apply psLimHom_ext
    intro i
    exact limit.lift_π ((psLimProj D i).mapCone s) k
  uniq s m hm := by
    apply psLimHom_ext
    intro i
    apply limit.hom_ext
    intro k
    have hmk := congrArg (fun φ : PsLimHom s.pt (F.obj k) => φ.app i) (hm k)
    change m.app i ≫ limit.π (F ⋙ psLimProj D i) k = (s.π.app k).app i at hmk
    exact hmk.trans (limit.lift_π ((psLimProj D i).mapCone s) k).symm

lemma psLim_hasFiniteLimits {I : Type} [Category.{0} I] (D : AbelianDiagram I) :
    HasFiniteLimits (PsLimObj D) :=
  HasFiniteLimits.mk fun _J _ _ =>
    HasLimitsOfShape.mk fun F =>
      HasLimit.mk ⟨psLimLimitCone F, psLimLimitIsLimit F⟩

lemma psLimProj_preservesFiniteLimits {I : Type} [Category.{0} I] (D : AbelianDiagram I) (i : I) :
    PreservesFiniteLimits (psLimProj D i) := by
  refine ⟨fun J _ _ => ⟨fun {F} => ?_⟩⟩
  refine preservesLimit_of_preserves_limit_cone (psLimLimitIsLimit F) ?_
  exact IsLimit.ofIsoLimit (limit.isLimit (F ⋙ psLimProj D i))
    (Cone.ext (Iso.refl _) (fun j => (Category.id_comp _).symm))

noncomputable def psLimColimitTransformed {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) {i j : I} (u : i ⟶ j) :
    Cocone (F ⋙ psLimProj D j) :=
  (Cocone.precompose (psLimDiagIso F u).inv).obj
    ((D.map u).functor.mapCocone (colimit.cocone (F ⋙ psLimProj D i)))

noncomputable def psLimColimitTransformedIsColimit {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) {i j : I} (u : i ⟶ j) :
    IsColimit (psLimColimitTransformed F u) := by
  have : PreservesFiniteColimits (D.map u).functor := (D.map u).presFinColim
  exact (IsColimit.precomposeInvEquiv (psLimDiagIso F u) _).symm
    (isColimitOfPreserves (D.map u).functor (colimit.isColimit (F ⋙ psLimProj D i)))

noncomputable def psLimColimitIso {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (colimit (F ⋙ psLimProj D i)) ≅ colimit (F ⋙ psLimProj D j) :=
  (psLimColimitTransformedIsColimit F u).coconePointUniqueUpToIso
    (colimit.isColimit (F ⋙ psLimProj D j))

lemma psLimColimitIso_ι_hom {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) {i j : I} (u : i ⟶ j) (k : J) :
    (D.map u).functor.map (colimit.ι (F ⋙ psLimProj D i) k) ≫ (psLimColimitIso F u).hom =
      ((F.obj k).iso u).hom ≫ colimit.ι (F ⋙ psLimProj D j) k := by
  have h := (psLimColimitTransformedIsColimit F u).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (F ⋙ psLimProj D j)) k
  change (((F.obj k).iso u).inv ≫
      (D.map u).functor.map (colimit.ι (F ⋙ psLimProj D i) k)) ≫
      (psLimColimitIso F u).hom = colimit.ι (F ⋙ psLimProj D j) k at h
  exact (Iso.inv_comp_eq ((F.obj k).iso u)).mp ((Category.assoc _ _ _).symm.trans h)

noncomputable def psLimColimitObj {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) : PsLimObj D where
  obj i := colimit (F ⋙ psLimProj D i)
  iso u := psLimColimitIso F u
  iso_id i := by
    have : PreservesFiniteColimits (D.map (𝟙 i)).functor := (D.map (𝟙 i)).presFinColim
    apply (isColimitOfPreserves (D.map (𝟙 i)).functor
      (colimit.isColimit (F ⋙ psLimProj D i))).hom_ext
    intro k
    dsimp
    have h1 := psLimColimitIso_ι_hom F (𝟙 i) k
    rw [(F.obj k).iso_id i] at h1
    have hnat := functor_eq_naturality (D.map_id i) (colimit.ι (F ⋙ psLimProj D i) k)
    simp only [Functor.id_obj, Functor.id_map] at hnat
    exact h1.trans hnat.symm
  iso_comp {i j k} u v := by
    have : PreservesFiniteColimits (D.map (u ≫ v)).functor := (D.map (u ≫ v)).presFinColim
    apply (isColimitOfPreserves (D.map (u ≫ v)).functor
      (colimit.isColimit (F ⋙ psLimProj D i))).hom_ext
    intro x
    dsimp
    let fι := colimit.ι (F ⋙ psLimProj D i) x
    let gι := colimit.ι (F ⋙ psLimProj D j) x
    let hι := colimit.ι (F ⋙ psLimProj D k) x
    let E_x := eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj k).obj =>
      K.obj ((F.obj x).obj i)) (D.map_comp u v))
    let Pu := (psLimColimitIso F u).hom
    let Pv := (psLimColimitIso F v).hom
    let Xu := ((F.obj x).iso u).hom
    let Xv := ((F.obj x).iso v).hom
    let Fv := (D.map v).functor
    let Fu := (D.map u).functor
    have h1 := psLimColimitIso_ι_hom F (u ≫ v) x
    have h2 : ((F.obj x).iso (u ≫ v)).hom ≫ hι = E_x ≫ Fv.map Xu ≫ Xv ≫ hι :=
      (congrArg (· ≫ hι) ((F.obj x).iso_comp u v)).trans
        ((Category.assoc _ _ _).trans (congrArg (E_x ≫ ·) (Category.assoc _ _ _)))
    have hnat : (D.map (u ≫ v)).functor.map fι ≫
        eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj k).obj =>
          K.obj (colimit (F ⋙ psLimProj D i))) (D.map_comp u v)) =
        E_x ≫ Fv.map (Fu.map fι) :=
      functor_eq_naturality (D.map_comp u v) fι
    have hu : Fv.map (Fu.map fι) ≫ Fv.map Pu = Fv.map Xu ≫ Fv.map gι :=
      (Fv.map_comp (Fu.map fι) Pu).symm.trans
        ((congrArg Fv.map (psLimColimitIso_ι_hom F u x)).trans (Fv.map_comp Xu gι))
    have hv : Fv.map gι ≫ Pv = Xv ≫ hι := psLimColimitIso_ι_hom F v x
    have s1 := (Category.assoc ((D.map (u ≫ v)).functor.map fι)
      (eqToHom (congrArg (fun K : (D.obj i).obj ⥤ (D.obj k).obj =>
        K.obj (colimit (F ⋙ psLimProj D i))) (D.map_comp u v)))
      (Fv.map Pu ≫ Pv)).symm
    have s2 := congrArg (· ≫ (Fv.map Pu ≫ Pv)) hnat
    have s3 := (Category.assoc E_x (Fv.map (Fu.map fι)) (Fv.map Pu ≫ Pv)).trans
      (congrArg (E_x ≫ ·) (Category.assoc (Fv.map (Fu.map fι)) (Fv.map Pu) Pv).symm)
    have s4 := congrArg (E_x ≫ · ≫ Pv) hu
    have s5 := congrArg (E_x ≫ ·) (Category.assoc (Fv.map Xu) (Fv.map gι) Pv)
    have s6 := congrArg (E_x ≫ Fv.map Xu ≫ ·) hv
    have h3 := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    exact h1.trans (h2.trans h3.symm)

noncomputable def psLimColimitCocone {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) :
    Cocone F where
  pt := psLimColimitObj F
  ι :=
    { app := fun k =>
        { app := fun i => colimit.ι (F ⋙ psLimProj D i) k
          comm := fun u => psLimColimitIso_ι_hom F u k }
      naturality := fun {k₁ k₂} m => by
        apply psLimHom_ext
        intro i
        change (F.map m).app i ≫ colimit.ι (F ⋙ psLimProj D i) k₂ =
          colimit.ι (F ⋙ psLimProj D i) k₁ ≫ 𝟙 _
        rw [Category.comp_id]
        exact colimit.w (F ⋙ psLimProj D i) m }

noncomputable def psLimColimitIsColimit {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ PsLimObj D) :
    IsColimit (psLimColimitCocone F) :=
  { desc := fun s =>
      let desc_app : ∀ k : I, colimit (F ⋙ psLimProj D k) ⟶ s.pt.obj k := fun k =>
        colimit.desc (F ⋙ psLimProj D k) ((psLimProj D k).mapCocone s)
      have hfac : ∀ k : I, ∀ x : J,
          colimit.ι (F ⋙ psLimProj D k) x ≫ desc_app k = (s.ι.app x).app k := fun k x =>
        colimit.ι_desc ((psLimProj D k).mapCocone s) x
      { app := desc_app
        comm := fun {i j} u => by
          have : PreservesFiniteColimits (D.map u).functor := (D.map u).presFinColim
          apply (isColimitOfPreserves (D.map u).functor
            (colimit.isColimit (F ⋙ psLimProj D i))).hom_ext
          intro x
          dsimp [psLimColimitCocone, psLimColimitObj]
          have h1 : (D.map u).functor.map (colimit.ι (F ⋙ psLimProj D i) x) ≫
              (D.map u).functor.map (desc_app i) ≫ (s.pt.iso u).hom =
              (D.map u).functor.map ((s.ι.app x).app i) ≫ (s.pt.iso u).hom := by
            rw [← Category.assoc, ← Functor.map_comp]
            congr 2
            exact hfac i x
          have h2 : (D.map u).functor.map ((s.ι.app x).app i) ≫ (s.pt.iso u).hom =
              ((F.obj x).iso u).hom ≫ (s.ι.app x).app j := (s.ι.app x).comm u
          have h3a : ((F.obj x).iso u).hom ≫ (s.ι.app x).app j =
              ((F.obj x).iso u).hom ≫ colimit.ι (F ⋙ psLimProj D j) x ≫ desc_app j := by
            congr 1
            exact (hfac j x).symm
          have h3b : ((F.obj x).iso u).hom ≫ colimit.ι (F ⋙ psLimProj D j) x ≫ desc_app j =
              (D.map u).functor.map (colimit.ι (F ⋙ psLimProj D i) x) ≫
                (psLimColimitIso F u).hom ≫ desc_app j :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ desc_app j) (psLimColimitIso_ι_hom F u x).symm).trans
                (Category.assoc _ _ _))
          exact h1.trans (h2.trans (h3a.trans h3b)) }
    fac := fun s k => by
      apply psLimHom_ext
      intro i
      exact colimit.ι_desc ((psLimProj D i).mapCocone s) k
    uniq := fun s m hm => by
      apply psLimHom_ext
      intro i
      apply colimit.hom_ext
      intro k
      have hmk := congrArg (fun φ : PsLimHom (F.obj k) s.pt => φ.app i) (hm k)
      change colimit.ι (F ⋙ psLimProj D i) k ≫ m.app i = (s.ι.app k).app i at hmk
      rw [hmk]
      exact (colimit.ι_desc ((psLimProj D i).mapCocone s) k).symm }

lemma psLim_hasFiniteColimits {I : Type} [Category.{0} I] (D : AbelianDiagram I) :
    HasFiniteColimits (PsLimObj D) :=
  HasFiniteColimits.mk fun _J _ _ =>
    HasColimitsOfShape.mk fun F =>
      HasColimit.mk ⟨psLimColimitCocone F, psLimColimitIsColimit F⟩

lemma psLimProj_preservesFiniteColimits {I : Type} [Category.{0} I] (D : AbelianDiagram I) (i : I) :
    PreservesFiniteColimits (psLimProj D i) := by
  refine ⟨fun J _ _ => ⟨fun {F} => ?_⟩⟩
  refine preservesColimit_of_preserves_colimit_cocone (psLimColimitIsColimit F) ?_
  exact IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ psLimProj D i))
    (Cocone.ext (Iso.refl _) (fun j => Category.comp_id _))

noncomputable def psLimAbelian {I : Type} [Category.{0} I] (D : AbelianDiagram I) :
    @Abelian (PsLimObj D) (psLimCat D) := by
  letI : Category.{0} (PsLimObj D) := psLimCat D
  letI : Preadditive (PsLimObj D) := psLimPreadditive D
  have : HasFiniteLimits (PsLimObj D) := psLim_hasFiniteLimits D
  have : HasFiniteColimits (PsLimObj D) := psLim_hasFiniteColimits D
  have hpresLim : ∀ i : I, PreservesFiniteLimits (psLimProj D i) :=
    psLimProj_preservesFiniteLimits D
  have hpresColim : ∀ i : I, PreservesFiniteColimits (psLimProj D i) :=
    psLimProj_preservesFiniteColimits D
  have hpresZero : ∀ i : I, (psLimProj D i).PreservesZeroMorphisms := fun i =>
    { map_zero := fun X Y => by
        change (0 : X ⟶ Y).app i = 0
        rfl }
  have hNormalMono : IsNormalMonoCategory (PsLimObj D) :=
    { normalMonoOfMono := fun {X Y} f hf => by
        have hmono : ∀ i : I, Mono (f.app i) := fun i => by
          have := hpresLim i
          change Mono ((psLimProj D i).map f)
          infer_instance
        have hlim : ∀ i : I,
            IsLimit ((psLimProj D i).mapCone (KernelFork.ofι f (cokernel.condition f))) :=
          fun i => by
            have := hpresColim i
            have := hpresZero i
            have := hmono i
            exact Abelian.isLimitMapConeOfKernelForkOfι f (psLimProj D i)
        refine ⟨⟨cokernel f, cokernel.π f, cokernel.condition f, ?_⟩⟩
        refine KernelFork.IsLimit.ofι f (cokernel.condition f)
          (fun {W'} g' eq' =>
            let lift_app : ∀ k : I, W'.obj k ⟶ X.obj k := fun k =>
              (hlim k).lift ((psLimProj D k).mapCone (KernelFork.ofι g' eq'))
            have hfac : ∀ k : I, lift_app k ≫ f.app k = g'.app k := fun k =>
              (hlim k).fac ((psLimProj D k).mapCone (KernelFork.ofι g' eq')) WalkingParallelPair.zero
            { app := lift_app
              comm := fun {i j} u => by
                have := hmono j
                rw [← cancel_mono (f.app j)]
                calc
                  ((D.map u).functor.map (lift_app i) ≫ (X.iso u).hom) ≫ f.app j
                      = (D.map u).functor.map (lift_app i) ≫ (X.iso u).hom ≫ f.app j := by
                        rw [Category.assoc]
                  _ = (D.map u).functor.map (lift_app i) ≫
                        (D.map u).functor.map (f.app i) ≫ (Y.iso u).hom := by rw [← f.comm u]
                  _ = (D.map u).functor.map (lift_app i ≫ f.app i) ≫ (Y.iso u).hom := by
                        rw [Functor.map_comp, Category.assoc]
                  _ = (D.map u).functor.map (g'.app i) ≫ (Y.iso u).hom := by rw [hfac i]
                  _ = (W'.iso u).hom ≫ g'.app j := g'.comm u
                  _ = (W'.iso u).hom ≫ (lift_app j ≫ f.app j) := by rw [hfac j]
                  _ = ((W'.iso u).hom ≫ lift_app j) ≫ f.app j := by rw [Category.assoc] })
          (fun {W'} g' eq' => by
            apply psLimHom_ext
            intro i
            exact (hlim i).fac
              ((psLimProj D i).mapCone (KernelFork.ofι g' eq')) WalkingParallelPair.zero)
          (fun {W'} g' eq' m hm => by
            apply psLimHom_ext
            intro i
            have := hmono i
            rw [← cancel_mono (f.app i)]
            have hmi := congrArg (fun φ : PsLimHom W' Y => φ.app i) hm
            have hfac_i := (hlim i).fac
              ((psLimProj D i).mapCone (KernelFork.ofι g' eq')) WalkingParallelPair.zero
            dsimp [psLimColimitCocone, psLimColimitObj] at hfac_i
            exact hmi.trans hfac_i.symm) }
  have hNormalEpi : IsNormalEpiCategory (PsLimObj D) :=
    { normalEpiOfEpi := fun {X Y} f hf => by
        have hepi : ∀ i : I, Epi (f.app i) := fun i => by
          have := hpresColim i
          change Epi ((psLimProj D i).map f)
          infer_instance
        have hcolim : ∀ i : I,
            IsColimit ((psLimProj D i).mapCocone (CokernelCofork.ofπ f (kernel.condition f))) :=
          fun i => by
            have := hpresLim i
            have := hpresZero i
            have := hepi i
            exact Abelian.isColimitMapCoconeOfCokernelCoforkOfπ f (psLimProj D i)
        refine ⟨⟨kernel f, kernel.ι f, kernel.condition f, ?_⟩⟩
        refine CokernelCofork.IsColimit.ofπ f (kernel.condition f)
          (fun {Z'} g' eq' =>
            let desc_app : ∀ k : I, Y.obj k ⟶ Z'.obj k := fun k =>
              (hcolim k).desc ((psLimProj D k).mapCocone (CokernelCofork.ofπ g' eq'))
            have hfac : ∀ k : I, f.app k ≫ desc_app k = g'.app k := fun k => by
              have h := (hcolim k).fac
                ((psLimProj D k).mapCocone (CokernelCofork.ofπ g' eq')) WalkingParallelPair.one
              exact h
            { app := desc_app
              comm := fun {i j} u => by
                have := hepi i
                have : Functor.PreservesZeroMorphisms (D.map u).functor :=
                  exactFunctor_presZero (D.map u)
                have hepi_u : Epi ((D.map u).functor.map (f.app i)) := by
                  have : PreservesColimitsOfShape WalkingSpan (D.map u).functor := by
                    have := (D.map u).presFinColim
                    infer_instance
                  infer_instance
                rw [← cancel_epi ((D.map u).functor.map (f.app i))]
                calc
                  (D.map u).functor.map (f.app i) ≫
                      (D.map u).functor.map (desc_app i) ≫ (Z'.iso u).hom
                      = (D.map u).functor.map (f.app i ≫ desc_app i) ≫ (Z'.iso u).hom := by
                        rw [Functor.map_comp, Category.assoc]
                  _ = (D.map u).functor.map (g'.app i) ≫ (Z'.iso u).hom := by rw [hfac i]
                  _ = (X.iso u).hom ≫ g'.app j := g'.comm u
                  _ = (X.iso u).hom ≫ (f.app j ≫ desc_app j) := by rw [hfac j]
                  _ = ((X.iso u).hom ≫ f.app j) ≫ desc_app j := by rw [Category.assoc]
                  _ = ((D.map u).functor.map (f.app i) ≫ (Y.iso u).hom) ≫ desc_app j := by
                        rw [← f.comm u]
                  _ = (D.map u).functor.map (f.app i) ≫ (Y.iso u).hom ≫ desc_app j := by
                        rw [Category.assoc] })
          (fun {Z'} g' eq' => by
            apply psLimHom_ext
            intro i
            exact (hcolim i).fac
              ((psLimProj D i).mapCocone (CokernelCofork.ofπ g' eq')) WalkingParallelPair.one)
          (fun {Z'} g' eq' m hm => by
            apply psLimHom_ext
            intro i
            have := hepi i
            rw [← cancel_epi (f.app i)]
            have hmi := congrArg (fun φ : PsLimHom X Z' => φ.app i) hm
            have hfac_i := (hcolim i).fac
              ((psLimProj D i).mapCocone (CokernelCofork.ofπ g' eq')) WalkingParallelPair.one
            dsimp [psLimColimitCocone, psLimColimitObj] at hfac_i
            exact hmi.trans hfac_i.symm) }
  exact
    { toPreadditive := inferInstance
      toIsNormalMonoCategory := hNormalMono
      toIsNormalEpiCategory := hNormalEpi
      has_finite_products := inferInstance
      has_kernels := inferInstance
      has_cokernels := inferInstance }

lemma part4 :
    ∀ (I : Type) [Category.{0} I] (D : AbelianDiagram I),
      ∃ (instCat : Category.{0} (PsLimObj D)),
        (∀ X Y : PsLimObj D, instCat.Hom X Y = PsLimHom X Y) ∧
        Nonempty (@Abelian (PsLimObj D) instCat) ∧
        (∀ i : I, ∃ (π : @Functor (PsLimObj D) instCat (D.obj i).obj (D.obj i).cat),
          (∀ X : PsLimObj D, π.obj X = X.obj i) ∧
          @PreservesFiniteLimits (PsLimObj D) instCat (D.obj i).obj (D.obj i).cat π ∧
          @PreservesFiniteColimits (PsLimObj D) instCat (D.obj i).obj (D.obj i).cat π) := by
  intro I _ D
  refine ⟨psLimCat D, fun _ _ => rfl, ⟨psLimAbelian D⟩, fun i => ?_⟩
  refine ⟨psLimProj D i, fun X => ?_,
    psLimProj_preservesFiniteLimits D i, psLimProj_preservesFiniteColimits D i⟩
  rfl

end PsLimSection

end OMA.P_mo_417504

theorem OMA.solution : type_of% @OMA.S_mo_417504.main :=
  ⟨OMA.P_mo_417504.part1, OMA.P_mo_417504.part2, OMA.P_mo_417504.part3, OMA.P_mo_417504.part4⟩
