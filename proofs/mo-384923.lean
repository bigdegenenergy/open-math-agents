import OMAStatements.S_mo_384923

open CategoryTheory Bicategory OMA.S_mo_384923

namespace OMA.P_mo_384923

universe w v u

structure PathBicat (B : Type u) : Type u where
  val : B

inductive PathHom (B : Type u) [Bicategory.{w, v} B] : B → B → Type (max u v)
  | nil (a : B) : PathHom B a a
  | cons {a b c : B} (f : a ⟶ b) (p : PathHom B b c) : PathHom B a c

section PathBicat

variable {B : Type u} [Bicategory.{w, v} B]

def pcomp {a b c : B} : PathHom B a b → PathHom B b c → PathHom B a c
  | .nil _, q => q
  | .cons f p, q => .cons f (pcomp p q)

@[local simp]
lemma pcomp_nil {a b : B} : ∀ (p : PathHom B a b), pcomp p (.nil b) = p
  | .nil _ => rfl
  | .cons f p => congrArg (PathHom.cons f) (pcomp_nil p)

lemma pcomp_assoc {a b c d : B} :
    ∀ (p : PathHom B a b) (q : PathHom B b c) (r : PathHom B c d),
      pcomp (pcomp p q) r = pcomp p (pcomp q r)
  | .nil _, _, _ => rfl
  | .cons f p, q, r => congrArg (PathHom.cons f) (pcomp_assoc p q r)

def eval {a b : B} : PathHom B a b → (a ⟶ b)
  | .nil a => 𝟙 a
  | .cons f p => f ≫ eval p

def evalComp {a b c : B} :
    (p : PathHom B a b) → (q : PathHom B b c) → (eval (pcomp p q) ≅ eval p ≫ eval q)
  | .nil _, q => (λ_ (eval q)).symm
  | .cons f p, q => whiskerLeftIso f (evalComp p q) ≪≫ (α_ f (eval p) (eval q)).symm

lemma evalComp_nil_right {a b : B} :
    ∀ (p : PathHom B a b),
      (evalComp p (.nil b)).hom = eqToHom (congrArg eval (pcomp_nil p)) ≫ (ρ_ (eval p)).inv
  | .nil a => by
    change (λ_ (𝟙 a)).inv = 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).inv
    rw [Category.id_comp, unitors_inv_equal]
  | .cons f p => by
    change (f ◁ (evalComp p (.nil b)).hom) ≫ (α_ f (eval p) (𝟙 b)).inv =
      eqToHom (congrArg eval (pcomp_nil (.cons f p))) ≫ (ρ_ (f ≫ eval p)).inv
    rw [evalComp_nil_right p]
    change (f ◁ (eqToHom (congrArg eval (pcomp_nil p)) ≫ (ρ_ (eval p)).inv)) ≫
        (α_ f (eval p) (𝟙 b)).inv =
      eqToHom (congrArg eval (pcomp_nil (.cons f p))) ≫ (ρ_ (f ≫ eval p)).inv
    rw [whiskerLeft_comp, Category.assoc]
    have h1 : f ◁ eqToHom (congrArg eval (pcomp_nil p)) =
        eqToHom (congrArg eval (pcomp_nil (.cons f p))) := by
      simp [eval, pcomp_nil]
      rfl
    rw [h1]
    congr 1
    rw [← cancel_mono (ρ_ (f ≫ eval p)).hom, Iso.inv_hom_id, Category.assoc, rightUnitor_comp]
    simp [← whiskerLeft_comp]

lemma evalComp_assoc {a b c d : B} :
    ∀ (p : PathHom B a b) (q : PathHom B b c) (r : PathHom B c d),
      (evalComp (pcomp p q) r).hom ≫ ((evalComp p q).hom ▷ eval r) ≫
          (α_ (eval p) (eval q) (eval r)).hom =
        eqToHom (congrArg eval (pcomp_assoc p q r)) ≫
          (evalComp p (pcomp q r)).hom ≫ (eval p ◁ (evalComp q r).hom)
  | .nil a, q, r => by
    change (evalComp q r).hom ≫ ((λ_ (eval q)).inv ▷ eval r) ≫
        (α_ (𝟙 a) (eval q) (eval r)).hom =
      𝟙 (eval (pcomp q r)) ≫ (λ_ (eval (pcomp q r))).inv ≫ (𝟙 a ◁ (evalComp q r).hom)
    rw [Category.id_comp]
    have h1 : ((λ_ (eval q)).inv ▷ eval r) ≫ (α_ (𝟙 a) (eval q) (eval r)).hom =
        (λ_ (eval q ≫ eval r)).inv := by
      rw [← Iso.eq_comp_inv]
      simp
    rw [h1]
    simp
  | .cons f p, q, r => by
    change ((f ◁ (evalComp (pcomp p q) r).hom) ≫ (α_ f (eval (pcomp p q)) (eval r)).inv) ≫
        (((f ◁ (evalComp p q).hom) ≫ (α_ f (eval p) (eval q)).inv) ▷ eval r) ≫
        (α_ (f ≫ eval p) (eval q) (eval r)).hom =
      eqToHom (congrArg eval (pcomp_assoc (.cons f p) q r)) ≫
        ((f ◁ (evalComp p (pcomp q r)).hom) ≫ (α_ f (eval p) (eval (pcomp q r))).inv) ≫
        ((f ≫ eval p) ◁ (evalComp q r).hom)
    rw [Category.assoc, comp_whiskerRight, Category.assoc]
    have hwa : (α_ f (eval (pcomp p q)) (eval r)).inv ≫ ((f ◁ (evalComp p q).hom) ▷ eval r) =
        (f ◁ ((evalComp p q).hom ▷ eval r)) ≫ (α_ f (eval p ≫ eval q) (eval r)).inv := by
      rw [whisker_assoc]
      simp
    rw [← Category.assoc (α_ f (eval (pcomp p q)) (eval r)).inv, hwa, Category.assoc]
    have hpent : (α_ f (eval p ≫ eval q) (eval r)).inv ≫
        ((α_ f (eval p) (eval q)).inv ▷ eval r) ≫ (α_ (f ≫ eval p) (eval q) (eval r)).hom =
        (f ◁ (α_ (eval p) (eval q) (eval r)).hom) ≫ (α_ f (eval p) (eval q ≫ eval r)).inv := by
      rw [Iso.inv_comp_eq, ← cancel_mono (α_ f (eval p) (eval q ≫ eval r)).hom, Category.assoc,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hp := Bicategory.pentagon f (eval p) (eval q) (eval r)
      calc
        ((α_ f (eval p) (eval q)).inv ▷ eval r) ≫ (α_ (f ≫ eval p) (eval q) (eval r)).hom ≫
            (α_ f (eval p) (eval q ≫ eval r)).hom
          = ((α_ f (eval p) (eval q)).inv ▷ eval r) ≫
              (((α_ f (eval p) (eval q)).hom ▷ eval r) ≫
                (α_ f (eval p ≫ eval q) (eval r)).hom ≫
                (f ◁ (α_ (eval p) (eval q) (eval r)).hom)) := by
            rw [← hp]
        _ = (α_ f (eval p ≫ eval q) (eval r)).hom ≫ (f ◁ (α_ (eval p) (eval q) (eval r)).hom) := by
            rw [← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
              Category.id_comp]
    rw [hpent]
    rw [← Category.assoc (f ◁ (evalComp (pcomp p q) r).hom), ← whiskerLeft_comp,
      ← Category.assoc (f ◁ _), ← whiskerLeft_comp, Category.assoc (evalComp (pcomp p q) r).hom,
      evalComp_assoc p q r, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
    have h1 : f ◁ eqToHom (congrArg eval (pcomp_assoc p q r)) =
        eqToHom (congrArg eval (pcomp_assoc (.cons f p) q r)) := by
      simp [eval, pcomp_assoc]
      rfl
    rw [h1]
    congr 1
    change f ◁ (evalComp p (pcomp q r)).hom ≫ f ◁ eval p ◁ (evalComp q r).hom ≫
        (α_ f (eval p) (eval q ≫ eval r)).inv =
      (f ◁ (evalComp p (pcomp q r)).hom ≫ (α_ f (eval p) (eval (pcomp q r))).inv) ≫
        (f ≫ eval p) ◁ (evalComp q r).hom
    rw [Category.assoc (f ◁ (evalComp p (pcomp q r)).hom)]
    congr 1
    rw [comp_whiskerLeft]
    simp

instance pathHomCategory (a b : B) : Category.{w} (PathHom B a b) where
  Hom p q := eval p ⟶ eval q
  id p := 𝟙 (eval p)
  comp η θ := η ≫ θ

lemma eqToHom_pathHom {a b : B} {p q : PathHom B a b} (h : p = q) :
    @eqToHom (PathHom B a b) _ p q h = eqToHom (congrArg eval h) := by
  cases h
  rfl

def pwhiskerLeft {a b c : B} :
    (p : PathHom B a b) → {q r : PathHom B b c} → (eval q ⟶ eval r) →
      (eval (pcomp p q) ⟶ eval (pcomp p r))
  | .nil _, _, _, η => η
  | .cons f p, _, _, η => f ◁ pwhiskerLeft p η

def pwhiskerRight {a b c : B} {p q : PathHom B a b} (η : eval p ⟶ eval q) (r : PathHom B b c) :
    eval (pcomp p r) ⟶ eval (pcomp q r) :=
  (evalComp p r).hom ≫ (η ▷ eval r) ≫ (evalComp q r).inv

lemma pwhiskerLeft_eq_evalComp {a b c : B} :
    ∀ (p : PathHom B a b) {q r : PathHom B b c} (η : eval q ⟶ eval r),
      pwhiskerLeft p η = (evalComp p q).hom ≫ (eval p ◁ η) ≫ (evalComp p r).inv
  | .nil _, _, _, η => by
    change η = (λ_ _).inv ≫ (𝟙 _ ◁ η) ≫ (λ_ _).hom
    simp
  | .cons f p, q, r, η => by
    change f ◁ pwhiskerLeft p η =
      ((f ◁ (evalComp p q).hom) ≫ (α_ f (eval p) (eval q)).inv) ≫
        ((f ≫ eval p) ◁ η) ≫
        ((α_ f (eval p) (eval r)).hom ≫ (f ◁ (evalComp p r).inv))
    rw [pwhiskerLeft_eq_evalComp p η, comp_whiskerLeft]
    simp

lemma pwhiskerLeft_id {a b c : B} :
    ∀ (p : PathHom B a b) (q : PathHom B b c), pwhiskerLeft p (𝟙 (eval q)) = 𝟙 (eval (pcomp p q))
  | .nil _, _ => rfl
  | .cons f p, q => by
    change f ◁ pwhiskerLeft p (𝟙 (eval q)) = 𝟙 (f ≫ eval (pcomp p q))
    rw [pwhiskerLeft_id p q, whiskerLeft_id]

lemma pwhiskerLeft_comp {a b c : B} :
    ∀ (p : PathHom B a b) {q r s : PathHom B b c} (η : eval q ⟶ eval r) (θ : eval r ⟶ eval s),
      pwhiskerLeft p (η ≫ θ) = pwhiskerLeft p η ≫ pwhiskerLeft p θ
  | .nil _, _, _, _, _, _ => rfl
  | .cons f p, _, _, _, η, θ => by
    change f ◁ pwhiskerLeft p (η ≫ θ) = (f ◁ pwhiskerLeft p η) ≫ (f ◁ pwhiskerLeft p θ)
    rw [pwhiskerLeft_comp p η θ, whiskerLeft_comp]

lemma pwhiskerLeft_eqToHom {a b c : B} (p : PathHom B a b) {q r : PathHom B b c} (h : q = r) :
    pwhiskerLeft p (eqToHom (congrArg eval h)) =
      eqToHom (congrArg eval (congrArg (pcomp p) h)) := by
  cases h
  simpa using pwhiskerLeft_id p q

lemma pwhiskerRight_eqToHom {a b c : B} {p q : PathHom B a b} (h : p = q) (r : PathHom B b c) :
    pwhiskerRight (eqToHom (congrArg eval h)) r =
      eqToHom (congrArg eval (congrArg (fun x => pcomp x r) h)) := by
  cases h
  simp [pwhiskerRight]

instance pathBicatCategoryStruct : CategoryStruct.{max u v} (PathBicat B) where
  Hom a b := PathHom B a.val b.val
  id a := PathHom.nil a.val
  comp p q := pcomp p q

instance pathBicatBicategory : Bicategory.{w, max u v} (PathBicat B) where
  homCategory a b := pathHomCategory a.val b.val
  whiskerLeft p _ _ η := pwhiskerLeft p η
  whiskerRight η r := pwhiskerRight η r
  associator p q r := @eqToIso (PathHom B _ _) (pathHomCategory _ _) _ _ (pcomp_assoc p q r)
  leftUnitor p := @Iso.refl (PathHom B _ _) (pathHomCategory _ _) p
  rightUnitor p := @eqToIso (PathHom B _ _) (pathHomCategory _ _) _ _ (pcomp_nil p)
  whiskerLeft_id p q := pwhiskerLeft_id p q
  whiskerLeft_comp p _ _ _ η θ := pwhiskerLeft_comp p η θ
  id_whiskerLeft {a b} {f g} η := by
    change η = 𝟙 (eval f) ≫ η ≫ 𝟙 (eval g)
    simp
  comp_whiskerLeft p q r r' η := by
    change pwhiskerLeft (pcomp p q) η =
      eqToHom (congrArg eval (pcomp_assoc p q r)) ≫
        pwhiskerLeft p (pwhiskerLeft q η) ≫
        eqToHom (congrArg eval (pcomp_assoc p q r').symm)
    rw [pwhiskerLeft_eq_evalComp (pcomp p q) η, pwhiskerLeft_eq_evalComp p,
      pwhiskerLeft_eq_evalComp q η]
    have h1 := evalComp_assoc p q r
    have h2 := evalComp_assoc p q r'
    have h2' : (evalComp p (pcomp q r')).inv ≫ eqToHom (congrArg eval (pcomp_assoc p q r').symm) =
        (eval p ◁ (evalComp q r').hom) ≫ (α_ (eval p) (eval q) (eval r')).inv ≫
          ((evalComp p q).inv ▷ eval r') ≫ (evalComp (pcomp p q) r').inv := by
      rw [Iso.inv_comp_eq]
      calc
        eqToHom (congrArg eval (pcomp_assoc p q r').symm)
          = eqToHom (congrArg eval (pcomp_assoc p q r').symm) ≫
              ((evalComp (pcomp p q) r').hom ≫ ((evalComp p q).hom ▷ eval r') ≫
                (α_ (eval p) (eval q) (eval r')).hom) ≫
              ((α_ (eval p) (eval q) (eval r')).inv ≫ ((evalComp p q).inv ▷ eval r') ≫
                (evalComp (pcomp p q) r').inv) := by
            simp [Category.assoc]
        _ = (evalComp p (pcomp q r')).hom ≫ (eval p ◁ (evalComp q r').hom) ≫
              (α_ (eval p) (eval q) (eval r')).inv ≫ ((evalComp p q).inv ▷ eval r') ≫
              (evalComp (pcomp p q) r').inv := by
            rw [h2]
            simp [Category.assoc]
    have h1' : eqToHom (congrArg eval (pcomp_assoc p q r)) ≫ (evalComp p (pcomp q r)).hom ≫
        (eval p ◁ (evalComp q r).hom) =
        (evalComp (pcomp p q) r).hom ≫ ((evalComp p q).hom ▷ eval r) ≫
          (α_ (eval p) (eval q) (eval r)).hom := h1.symm
    calc
      (evalComp (pcomp p q) r).hom ≫ (eval (pcomp p q) ◁ η) ≫ (evalComp (pcomp p q) r').inv
        = (evalComp (pcomp p q) r).hom ≫ ((evalComp p q).hom ▷ eval r) ≫
            (((eval p ≫ eval q) ◁ η) ≫ ((evalComp p q).inv ▷ eval r')) ≫
            (evalComp (pcomp p q) r').inv := by
          congr 1
          rw [← Category.assoc ((evalComp p q).hom ▷ eval r),
            ← Category.assoc ((evalComp p q).hom ▷ eval r),
            ← Bicategory.whisker_exchange (evalComp p q).hom η, Category.assoc, Category.assoc,
            ← Category.assoc ((evalComp p q).hom ▷ eval r'), ← comp_whiskerRight,
            Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
      _ = ((evalComp (pcomp p q) r).hom ≫ ((evalComp p q).hom ▷ eval r) ≫
            (α_ (eval p) (eval q) (eval r)).hom) ≫
            (eval p ◁ (eval q ◁ η)) ≫
            ((α_ (eval p) (eval q) (eval r')).inv ≫ ((evalComp p q).inv ▷ eval r') ≫
            (evalComp (pcomp p q) r').inv) := by
          rw [comp_whiskerLeft]
          simp [Category.assoc]
      _ = eqToHom (congrArg eval (pcomp_assoc p q r)) ≫
            (evalComp p (pcomp q r)).hom ≫
            (eval p ◁ ((evalComp q r).hom ≫ (eval q ◁ η) ≫ (evalComp q r').inv)) ≫
            (evalComp p (pcomp q r')).inv ≫ eqToHom (congrArg eval (pcomp_assoc p q r').symm) := by
          rw [← h1', whiskerLeft_comp, whiskerLeft_comp]
          simp only [Category.assoc]
          rw [h2']
          simp [Category.assoc, ← whiskerLeft_comp]
      _ = eqToHom (congrArg eval (pcomp_assoc p q r)) ≫
            ((evalComp p (pcomp q r)).hom ≫
              (eval p ◁ ((evalComp q r).hom ≫ (eval q ◁ η) ≫ (evalComp q r').inv)) ≫
              (evalComp p (pcomp q r')).inv) ≫
            eqToHom (congrArg eval (pcomp_assoc p q r').symm) := by
          simp [Category.assoc]
  id_whiskerRight p q := by
    change (evalComp p q).hom ≫ (𝟙 (eval p) ▷ eval q) ≫ (evalComp p q).inv = 𝟙 (eval (pcomp p q))
    simp
  comp_whiskerRight η θ i := by
    change (evalComp _ i).hom ≫ ((η ≫ θ) ▷ eval i) ≫ (evalComp _ i).inv =
      ((evalComp _ i).hom ≫ (η ▷ eval i) ≫ (evalComp _ i).inv) ≫
        ((evalComp _ i).hom ≫ (θ ▷ eval i) ≫ (evalComp _ i).inv)
    simp
  whiskerRight_id {a b} {p q} η := by
    change (evalComp p (.nil b.val)).hom ≫ (η ▷ 𝟙 b.val) ≫ (evalComp q (.nil b.val)).inv =
      eqToHom (congrArg eval (pcomp_nil p)) ≫ η ≫ eqToHom (congrArg eval (pcomp_nil q).symm)
    have hq : (evalComp q (.nil b.val)).inv =
        (ρ_ (eval q)).hom ≫ eqToHom (congrArg eval (pcomp_nil q).symm) := by
      apply (cancel_epi (evalComp q (.nil b.val)).hom).mp
      rw [Iso.hom_inv_id, evalComp_nil_right q]
      change 𝟙 (eval (pcomp q (.nil b.val))) =
        (eqToHom (congrArg eval (pcomp_nil q)) ≫ (ρ_ (eval q)).inv) ≫
          ((ρ_ (eval q)).hom ≫ eqToHom (congrArg eval (pcomp_nil q).symm))
      simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]
    rw [evalComp_nil_right p, hq, whiskerRight_id]
    change (eqToHom (congrArg eval (pcomp_nil p)) ≫ (ρ_ (eval p)).inv) ≫
        ((ρ_ (eval p)).hom ≫ η ≫ (ρ_ (eval q)).inv) ≫
        ((ρ_ (eval q)).hom ≫ eqToHom (congrArg eval (pcomp_nil q).symm)) =
      eqToHom (congrArg eval (pcomp_nil p)) ≫ η ≫ eqToHom (congrArg eval (pcomp_nil q).symm)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  whiskerRight_comp {a b c d} {p p'} η q r := by
    change (evalComp p (pcomp q r)).hom ≫ (η ▷ eval (pcomp q r)) ≫ (evalComp p' (pcomp q r)).inv =
      eqToHom (congrArg eval (pcomp_assoc p q r).symm) ≫
        ((evalComp (pcomp p q) r).hom ≫
          (((evalComp p q).hom ≫ (η ▷ eval q) ≫ (evalComp p' q).inv) ▷ eval r) ≫
          (evalComp (pcomp p' q) r).inv) ≫
        eqToHom (congrArg eval (pcomp_assoc p' q r))
    have h1 := evalComp_assoc p q r
    have h2 := evalComp_assoc p' q r
    have h1' : eqToHom (congrArg eval (pcomp_assoc p q r).symm) ≫
        (evalComp (pcomp p q) r).hom ≫ ((evalComp p q).hom ▷ eval r) =
        (evalComp p (pcomp q r)).hom ≫ (eval p ◁ (evalComp q r).hom) ≫
          (α_ (eval p) (eval q) (eval r)).inv := by
      rw [← cancel_mono (α_ (eval p) (eval q) (eval r)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    have h2' : ((evalComp p' q).inv ▷ eval r) ≫ (evalComp (pcomp p' q) r).inv ≫
        eqToHom (congrArg eval (pcomp_assoc p' q r)) =
        (α_ (eval p') (eval q) (eval r)).hom ≫ (eval p' ◁ (evalComp q r).inv) ≫
          (evalComp p' (pcomp q r)).inv := by
      rw [← cancel_epi ((evalComp p' q).hom ▷ eval r),
        ← cancel_epi (evalComp (pcomp p' q) r).hom]
      rw [← Category.assoc ((evalComp p' q).hom ▷ eval r), ← comp_whiskerRight, Iso.hom_inv_id,
        id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc,
        ← Category.assoc (evalComp (pcomp p' q) r).hom,
        ← Category.assoc ((evalComp (pcomp p' q) r).hom ≫ _),
        Category.assoc (evalComp (pcomp p' q) r).hom, h2]
      simp [Category.assoc, ← whiskerLeft_comp]
    calc
      (evalComp p (pcomp q r)).hom ≫ (η ▷ eval (pcomp q r)) ≫ (evalComp p' (pcomp q r)).inv
        = (evalComp p (pcomp q r)).hom ≫ (eval p ◁ (evalComp q r).hom) ≫
            (η ▷ (eval q ≫ eval r)) ≫ (eval p' ◁ (evalComp q r).inv) ≫
            (evalComp p' (pcomp q r)).inv := by
          rw [← Category.assoc (eval p ◁ (evalComp q r).hom),
            Bicategory.whisker_exchange η (evalComp q r).hom, Category.assoc,
            ← Category.assoc (eval p' ◁ (evalComp q r).hom), ← whiskerLeft_comp,
            Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
      _ = ((evalComp p (pcomp q r)).hom ≫ (eval p ◁ (evalComp q r).hom) ≫
            (α_ (eval p) (eval q) (eval r)).inv) ≫
            ((η ▷ eval q) ▷ eval r) ≫
            ((α_ (eval p') (eval q) (eval r)).hom ≫ (eval p' ◁ (evalComp q r).inv) ≫
              (evalComp p' (pcomp q r)).inv) := by
          rw [whiskerRight_comp]
          simp [Category.assoc]
      _ = eqToHom (congrArg eval (pcomp_assoc p q r).symm) ≫
            ((evalComp (pcomp p q) r).hom ≫
              (((evalComp p q).hom ≫ (η ▷ eval q) ≫ (evalComp p' q).inv) ▷ eval r) ≫
              (evalComp (pcomp p' q) r).inv) ≫
            eqToHom (congrArg eval (pcomp_assoc p' q r)) := by
          rw [← h1', ← h2']
          simp [Category.assoc]
  whisker_assoc {a b c d} p {q q'} η r := by
    change (evalComp (pcomp p q) r).hom ≫ (pwhiskerLeft p η ▷ eval r) ≫
        (evalComp (pcomp p q') r).inv =
      eqToHom (congrArg eval (pcomp_assoc p q r)) ≫
        pwhiskerLeft p ((evalComp q r).hom ≫ (η ▷ eval r) ≫ (evalComp q' r).inv) ≫
        eqToHom (congrArg eval (pcomp_assoc p q' r).symm)
    rw [pwhiskerLeft_eq_evalComp p η, pwhiskerLeft_eq_evalComp p]
    have h1 := evalComp_assoc p q r
    have h2 := evalComp_assoc p q' r
    have h2' : (evalComp p (pcomp q' r)).inv ≫ eqToHom (congrArg eval (pcomp_assoc p q' r).symm) =
        (eval p ◁ (evalComp q' r).hom) ≫ (α_ (eval p) (eval q') (eval r)).inv ≫
          ((evalComp p q').inv ▷ eval r) ≫ (evalComp (pcomp p q') r).inv := by
      rw [Iso.inv_comp_eq]
      calc
        eqToHom (congrArg eval (pcomp_assoc p q' r).symm)
          = eqToHom (congrArg eval (pcomp_assoc p q' r).symm) ≫
              ((evalComp (pcomp p q') r).hom ≫ ((evalComp p q').hom ▷ eval r) ≫
                (α_ (eval p) (eval q') (eval r)).hom) ≫
              ((α_ (eval p) (eval q') (eval r)).inv ≫ ((evalComp p q').inv ▷ eval r) ≫
                (evalComp (pcomp p q') r).inv) := by
            simp [Category.assoc]
        _ = (evalComp p (pcomp q' r)).hom ≫ (eval p ◁ (evalComp q' r).hom) ≫
              (α_ (eval p) (eval q') (eval r)).inv ≫ ((evalComp p q').inv ▷ eval r) ≫
              (evalComp (pcomp p q') r).inv := by
            rw [h2]
            simp [Category.assoc]
    calc
      (evalComp (pcomp p q) r).hom ≫
          (((evalComp p q).hom ≫ (eval p ◁ η) ≫ (evalComp p q').inv) ▷ eval r) ≫
          (evalComp (pcomp p q') r).inv
        = ((evalComp (pcomp p q) r).hom ≫ ((evalComp p q).hom ▷ eval r) ≫
            (α_ (eval p) (eval q) (eval r)).hom) ≫
            (eval p ◁ (η ▷ eval r)) ≫
            ((α_ (eval p) (eval q') (eval r)).inv ≫ ((evalComp p q').inv ▷ eval r) ≫
              (evalComp (pcomp p q') r).inv) := by
          rw [comp_whiskerRight, comp_whiskerRight, whisker_assoc]
          simp [Category.assoc]
      _ = eqToHom (congrArg eval (pcomp_assoc p q r)) ≫
            ((evalComp p (pcomp q r)).hom ≫
              (eval p ◁ ((evalComp q r).hom ≫ (η ▷ eval r) ≫ (evalComp q' r).inv)) ≫
              (evalComp p (pcomp q' r)).inv) ≫
            eqToHom (congrArg eval (pcomp_assoc p q' r).symm) := by
          rw [h1, whiskerLeft_comp, whiskerLeft_comp]
          simp only [Category.assoc]
          rw [h2']
          simp [Category.assoc, ← whiskerLeft_comp]
  whisker_exchange {a b c} {p q} {r s} η θ := by
    change pwhiskerLeft p θ ≫ pwhiskerRight η s = pwhiskerRight η r ≫ pwhiskerLeft q θ
    rw [pwhiskerLeft_eq_evalComp p θ, pwhiskerLeft_eq_evalComp q θ]
    simp only [pwhiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (eval p ◁ θ), Bicategory.whisker_exchange η θ, Category.assoc]
  pentagon p q r s := by
    change pwhiskerRight (eqToHom (congrArg eval (pcomp_assoc p q r))) s ≫
        eqToHom (congrArg eval (pcomp_assoc p (pcomp q r) s)) ≫
        pwhiskerLeft p (eqToHom (congrArg eval (pcomp_assoc q r s))) =
      eqToHom (congrArg eval (pcomp_assoc (pcomp p q) r s)) ≫
        eqToHom (congrArg eval (pcomp_assoc p q (pcomp r s)))
    rw [pwhiskerRight_eqToHom (pcomp_assoc p q r) s, pwhiskerLeft_eqToHom p (pcomp_assoc q r s),
      eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle p q := by
    change eqToHom (congrArg eval (pcomp_assoc p (.nil _) q)) ≫
        pwhiskerLeft p (𝟙 (eval q)) =
      pwhiskerRight (eqToHom (congrArg eval (pcomp_nil p))) q
    exact (congrArg (eqToHom (congrArg eval (pcomp_assoc p (.nil _) q)) ≫ ·)
      (pwhiskerLeft_id p q)).trans ((Category.comp_id _).trans
      (pwhiskerRight_eqToHom (pcomp_nil p) q).symm)

instance pathBicatStrict : Bicategory.Strict (PathBicat B) where
  id_comp := fun _ => rfl
  comp_id := fun p => pcomp_nil p
  assoc := fun p q r => pcomp_assoc p q r
  leftUnitor_eqToIso := fun _ => rfl
  rightUnitor_eqToIso := fun _ => rfl
  associator_eqToIso := fun _ _ _ => rfl

lemma evalComp_singleton_inv {a b c : B} (f : a ⟶ b) (r : PathHom B b c) :
    (evalComp (PathHom.cons f (.nil b)) r).inv = (ρ_ f).hom ▷ eval r := by
  change (α_ f (𝟙 b) (eval r)).hom ≫ (f ◁ (λ_ (eval r)).hom) = (ρ_ f).hom ▷ eval r
  exact Bicategory.triangle f (eval r)

lemma evalComp_singleton_hom {a b c : B} (f : a ⟶ b) (r : PathHom B b c) :
    (evalComp (PathHom.cons f (.nil b)) r).hom = (ρ_ f).inv ▷ eval r := by
  have h : (evalComp (PathHom.cons f (.nil b)) r).symm = whiskerRightIso (ρ_ f) (eval r) :=
    Iso.ext (evalComp_singleton_inv f r)
  have h' := congrArg Iso.inv h
  exact h'

lemma pwhiskerRight_singleton {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (r : PathHom B b c) :
    pwhiskerRight (p := PathHom.cons f (.nil b)) (q := PathHom.cons g (.nil b)) (η ▷ 𝟙 b) r =
      η ▷ eval r := by
  change (evalComp (PathHom.cons f (.nil b)) r).hom ≫ ((η ▷ 𝟙 b) ▷ eval r) ≫
      (evalComp (PathHom.cons g (.nil b)) r).inv = η ▷ eval r
  rw [evalComp_singleton_hom, evalComp_singleton_inv]
  change ((ρ_ f).inv ▷ eval r) ≫ ((η ▷ 𝟙 b) ▷ eval r) ≫ ((ρ_ g).hom ▷ eval r) = η ▷ eval r
  rw [← comp_whiskerRight, ← comp_whiskerRight]
  simp

lemma pwhiskerRight_mapComp {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (r : PathHom B c d) :
    pwhiskerRight (p := PathHom.cons (f ≫ g) (.nil c))
      (q := PathHom.cons f (PathHom.cons g (.nil c))) (α_ f g (𝟙 c)).hom r =
      (α_ f g (eval r)).hom := by
  change (evalComp (PathHom.cons (f ≫ g) (.nil c)) r).hom ≫ ((α_ f g (𝟙 c)).hom ▷ eval r) ≫
      (evalComp (PathHom.cons f (PathHom.cons g (.nil c))) r).inv = (α_ f g (eval r)).hom
  rw [evalComp_singleton_hom]
  have hinv : (evalComp (PathHom.cons f (PathHom.cons g (.nil c))) r).inv =
      (α_ f (g ≫ 𝟙 c) (eval r)).hom ≫ (f ◁ ((ρ_ g).hom ▷ eval r)) := by
    change (α_ f (g ≫ 𝟙 c) (eval r)).hom ≫ (f ◁ (evalComp (PathHom.cons g (.nil c)) r).inv) = _
    rw [evalComp_singleton_inv]
    rfl
  rw [hinv]
  have hwa : (α_ f (g ≫ 𝟙 c) (eval r)).hom ≫ (f ◁ ((ρ_ g).hom ▷ eval r)) =
      ((f ◁ (ρ_ g).hom) ▷ eval r) ≫ (α_ f g (eval r)).hom := by
    rw [whisker_assoc]
    simp
  rw [hwa]
  change ((ρ_ (f ≫ g)).inv ▷ eval r) ≫ ((α_ f g (𝟙 c)).hom ▷ eval r) ≫
      ((f ◁ (ρ_ g).hom) ▷ eval r) ≫ (α_ f g (eval r)).hom = (α_ f g (eval r)).hom
  rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, ← comp_whiskerRight]
  have h1 : (ρ_ (f ≫ g)).inv ≫ (α_ f g (𝟙 c)).hom ≫ (f ◁ (ρ_ g).hom) = 𝟙 (f ≫ g) := by
    rw [Iso.inv_comp_eq, Category.comp_id]
    simp
  rw [Category.assoc, h1, id_whiskerRight, Category.id_comp]

def isoOfEval {a b : B} {p q : PathHom B a b} (e : eval p ≅ eval q) : p ≅ q where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

def inclPseudo : Pseudofunctor B (PathBicat B) where
  obj a := ⟨a⟩
  map f := PathHom.cons f (.nil _)
  map₂ η := η ▷ 𝟙 _
  map₂_id f := by
    change 𝟙 f ▷ 𝟙 _ = 𝟙 (f ≫ 𝟙 _)
    simp
  map₂_comp η θ := by
    change (η ≫ θ) ▷ 𝟙 _ = (η ▷ 𝟙 _) ≫ (θ ▷ 𝟙 _)
    simp
  mapId a := isoOfEval (ρ_ (𝟙 a))
  mapComp f g := isoOfEval (α_ f g (𝟙 _))
  map₂_whisker_left f g h η := by
    change (f ◁ η) ▷ 𝟙 _ = (α_ f g (𝟙 _)).hom ≫ (f ◁ (η ▷ 𝟙 _)) ≫ (α_ f h (𝟙 _)).inv
    exact whisker_assoc f η (𝟙 _)
  map₂_whisker_right {a b c} {f g} η h := by
    change (η ▷ h) ▷ 𝟙 c =
      (α_ f h (𝟙 c)).hom ≫
        pwhiskerRight (p := PathHom.cons f (.nil b)) (q := PathHom.cons g (.nil b))
          (η ▷ 𝟙 b) (PathHom.cons h (.nil c)) ≫
        (α_ g h (𝟙 c)).inv
    rw [pwhiskerRight_singleton]
    change (η ▷ h) ▷ 𝟙 c = (α_ f h (𝟙 c)).hom ≫ (η ▷ (h ≫ 𝟙 c)) ≫ (α_ g h (𝟙 c)).inv
    rw [whiskerRight_comp]
    simp
  map₂_associator {a b c d} f g h := by
    have ha : (Bicategory.associator (a := (⟨a⟩ : PathBicat B)) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩)
        (PathHom.cons f (.nil b)) (PathHom.cons g (.nil c)) (PathHom.cons h (.nil d))).hom =
        𝟙 _ := by
      simp [Bicategory.Strict.associator_eqToIso]
      rfl
    rw [ha]
    change (α_ f g h).hom ▷ 𝟙 d =
      (α_ (f ≫ g) h (𝟙 d)).hom ≫
        pwhiskerRight (p := PathHom.cons (f ≫ g) (.nil c))
          (q := PathHom.cons f (PathHom.cons g (.nil c)))
          (α_ f g (𝟙 c)).hom (PathHom.cons h (.nil d)) ≫
        𝟙 (f ≫ g ≫ h ≫ 𝟙 d) ≫
        (f ◁ (α_ g h (𝟙 d)).inv) ≫
        (α_ f (g ≫ h) (𝟙 d)).inv
    rw [pwhiskerRight_mapComp]
    change (α_ f g h).hom ▷ 𝟙 d =
      (α_ (f ≫ g) h (𝟙 d)).hom ≫ (α_ f g (h ≫ 𝟙 d)).hom ≫ 𝟙 (f ≫ g ≫ h ≫ 𝟙 d) ≫
        (f ◁ (α_ g h (𝟙 d)).inv) ≫ (α_ f (g ≫ h) (𝟙 d)).inv
    rw [Category.id_comp, ← Category.assoc (α_ (f ≫ g) h (𝟙 d)).hom,
      ← Bicategory.pentagon f g h (𝟙 d)]
    simp [Category.assoc]
  map₂_left_unitor {a b} f := by
    have hl : (Bicategory.leftUnitor (a := (⟨a⟩ : PathBicat B)) (b := ⟨b⟩)
        (PathHom.cons f (.nil b))).hom = 𝟙 _ := rfl
    rw [hl]
    change (λ_ f).hom ▷ 𝟙 b =
      (α_ (𝟙 a) f (𝟙 b)).hom ≫
        pwhiskerRight (p := PathHom.cons (𝟙 a) (.nil a)) (q := PathHom.nil a)
          (ρ_ (𝟙 a)).hom (PathHom.cons f (.nil b)) ≫ 𝟙 (f ≫ 𝟙 b)
    unfold pwhiskerRight
    rw [evalComp_singleton_hom]
    change (λ_ f).hom ▷ 𝟙 b =
      (α_ (𝟙 a) f (𝟙 b)).hom ≫
        (((ρ_ (𝟙 a)).inv ▷ (f ≫ 𝟙 b)) ≫ ((ρ_ (𝟙 a)).hom ▷ (f ≫ 𝟙 b)) ≫
          (λ_ (f ≫ 𝟙 b)).hom) ≫ 𝟙 (f ≫ 𝟙 b)
    simp only [Category.assoc, Category.comp_id, leftUnitor_comp]
    rw [← Category.assoc ((ρ_ (𝟙 a)).inv ▷ (f ≫ 𝟙 b)), ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
  map₂_right_unitor {a b} f := by
    have hr : (Bicategory.rightUnitor (a := (⟨a⟩ : PathBicat B)) (b := ⟨b⟩)
        (PathHom.cons f (.nil b))).hom = 𝟙 _ := by
      simp [Bicategory.Strict.rightUnitor_eqToIso]
      rfl
    rw [hr]
    change (ρ_ f).hom ▷ 𝟙 b = (α_ f (𝟙 b) (𝟙 b)).hom ≫ (f ◁ (ρ_ (𝟙 b)).hom) ≫ 𝟙 (f ≫ 𝟙 b)
    rw [Category.comp_id]
    simp

def evalFunctor (a b : B) : PathHom B a b ⥤ (a ⟶ b) where
  obj p := eval p
  map η := η

def homEquivBicat (a b : B) : (a ⟶ b) ≌ PathHom B a b :=
  CategoryTheory.Equivalence.mk
    (homFunctor inclPseudo a b)
    (evalFunctor a b)
    (NatIso.ofComponents (fun f => (ρ_ f).symm) (fun {f g} η => by
      change η ≫ (ρ_ g).inv = (ρ_ f).inv ≫ (η ▷ 𝟙 b)
      simp))
    (NatIso.ofComponents (fun p => isoOfEval (ρ_ (eval p))) (fun {p q} η => by
      change (η ▷ 𝟙 b) ≫ (ρ_ (eval q)).hom = (ρ_ (eval p)).hom ≫ η
      simp))

lemma biequivalent_pathBicat : Biequivalent B (PathBicat B) := by
  refine ⟨inclPseudo, ?_, ?_⟩
  · intro a b
    exact (homEquivBicat a b).isEquivalence_functor
  · intro c
    exact ⟨c.val, ⟨Bicategory.Equivalence.id c⟩⟩

section RightClosed

variable (hB : RightClosed B)

noncomputable def rightAdjB {a b : B} (f : a ⟶ b) (z : B) : (a ⟶ z) ⥤ (b ⟶ z) :=
  letI := hB a b z f
  (precomp f z).rightAdjoint

noncomputable def adjB {a b : B} (f : a ⟶ b) (z : B) : precomp f z ⊣ rightAdjB hB f z :=
  letI := hB a b z f
  Adjunction.ofIsLeftAdjoint (precomp f z)

def precomp1 {a b : B} (f : a ⟶ b) (z : B) : PathHom B b z ⥤ PathHom B a z where
  obj k := PathHom.cons f k
  map η := f ◁ η
  map_id X := whiskerLeft_id f (eval X)
  map_comp η θ := whiskerLeft_comp f η θ

noncomputable def R1 {a b : B} (f : a ⟶ b) (z : B) : PathHom B a z ⥤ PathHom B b z where
  obj k := PathHom.cons ((rightAdjB hB f z).obj (eval k)) (.nil z)
  map η := (rightAdjB hB f z).map η ▷ 𝟙 z
  map_id X := by
    change (rightAdjB hB f z).map (𝟙 (eval X)) ▷ 𝟙 z =
      𝟙 ((rightAdjB hB f z).obj (eval X) ≫ 𝟙 z)
    simp
  map_comp η θ := by
    change (rightAdjB hB f z).map (η ≫ θ) ▷ 𝟙 z =
      ((rightAdjB hB f z).map η ▷ 𝟙 z) ≫ ((rightAdjB hB f z).map θ ▷ 𝟙 z)
    simp

noncomputable def adj1 {a b : B} (f : a ⟶ b) (z : B) : precomp1 f z ⊣ R1 hB f z :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun m k =>
        ((adjB hB f z).homEquiv (eval m) (eval k)).trans
          (Iso.homCongr (Iso.refl (eval m)) (ρ_ ((rightAdjB hB f z).obj (eval k))).symm)
      homEquiv_naturality_left_symm := fun {m' m k} g v => by
        let g' : eval m' ⟶ eval m := g
        let v' : eval m ⟶ (rightAdjB hB f z).obj (eval k) ≫ 𝟙 z := v
        change ((adjB hB f z).homEquiv (eval m') (eval k)).symm
            (𝟙 (eval m') ≫ (g' ≫ v') ≫ (ρ_ _).hom) =
          (f ◁ g') ≫ ((adjB hB f z).homEquiv (eval m) (eval k)).symm
            (𝟙 (eval m) ≫ v' ≫ (ρ_ _).hom)
        rw [Category.id_comp, Category.id_comp, Category.assoc]
        exact (adjB hB f z).homEquiv_naturality_left_symm g' (v' ≫ (ρ_ _).hom)
      homEquiv_naturality_right := fun {m k k'} u g => by
        let u' : (S_mo_384923.precomp f z).obj (eval m) ⟶ eval k := u
        let g' : eval k ⟶ eval k' := g
        change 𝟙 (eval m) ≫ ((adjB hB f z).homEquiv (eval m) (eval k') (u' ≫ g')) ≫ (ρ_ _).inv =
          (𝟙 (eval m) ≫ ((adjB hB f z).homEquiv (eval m) (eval k) u') ≫ (ρ_ _).inv) ≫
            ((rightAdjB hB f z).map g' ▷ 𝟙 z)
        rw [Category.id_comp, Category.id_comp, Adjunction.homEquiv_naturality_right,
          Category.assoc, Category.assoc]
        congr 1
        exact rightUnitor_inv_naturality ((rightAdjB hB f z).map g') }

noncomputable def pathRAux {a b : B} :
    PathHom B a b → (z : B) → PathHom B a z ⥤ PathHom B b z
  | .nil a, z => 𝟭 (PathHom B a z)
  | .cons f p, z => R1 hB f z ⋙ pathRAux p z

noncomputable def pathR {a b : PathBicat B} (p : a ⟶ b) (z : PathBicat B) :
    (a ⟶ z) ⥤ (b ⟶ z) :=
  pathRAux hB p z.val

lemma pathRAux_comp {a b c : B} :
    ∀ (p : PathHom B a b) (q : PathHom B b c) (z : B),
      pathRAux hB p z ⋙ pathRAux hB q z = pathRAux hB (pcomp p q) z
  | .nil _, _, _ => rfl
  | .cons f p, q, z => by
    change (R1 hB f z ⋙ pathRAux hB p z) ⋙ pathRAux hB q z =
      R1 hB f z ⋙ pathRAux hB (pcomp p q) z
    rw [← pathRAux_comp p q z]
    rfl

noncomputable def pathAdjAux {a b : B} :
    (p : PathHom B a b) → (z : PathBicat B) →
      precomp (B := PathBicat B) (a := ⟨a⟩) (b := ⟨b⟩) p z ⊣ pathRAux hB p z.val
  | .nil _, _ => CategoryTheory.Adjunction.id
  | .cons f p, z => (pathAdjAux p z).comp (adj1 hB f z.val)

noncomputable def pathAdj {a b : PathBicat B} (p : a ⟶ b) (z : PathBicat B) :
    precomp (B := PathBicat B) p z ⊣ pathR hB p z :=
  pathAdjAux hB p z

lemma pathAdjAux_homEquiv_cons {a b c : B} (f : a ⟶ b) (p : PathHom B b c) (z : PathBicat B)
    (m : PathHom B c z.val) (k : PathHom B a z.val)
    (u : (precomp (B := PathBicat B) (a := ⟨a⟩) (b := ⟨c⟩) (PathHom.cons f p) z).obj m ⟶ k) :
    (pathAdjAux hB (PathHom.cons f p) z).homEquiv m k u =
      (pathAdjAux hB p z).homEquiv m ((R1 hB f z.val).obj k)
        ((adj1 hB f z.val).homEquiv ((precomp (B := PathBicat B) (a := ⟨b⟩) (b := ⟨c⟩) p z).obj m) k u) := by
  have h := congrFun (congrFun (Adjunction.comp_homEquiv (pathAdjAux hB p z) (adj1 hB f z.val)) m) k
  exact congrFun (congrArg DFunLike.coe h) u

lemma pathAdjAux_counit_cons {a b c : B} (f : a ⟶ b) (p : PathHom B b c) (z : PathBicat B)
    (k : PathHom B a z.val) :
    (pathAdjAux hB (PathHom.cons f p) z).counit.app k =
      (precomp1 f z.val).map ((pathAdjAux hB p z).counit.app ((R1 hB f z.val).obj k)) ≫
        (adj1 hB f z.val).counit.app k := by
  simp [pathAdjAux, Adjunction.comp_counit_app]
  rfl

lemma pathAdjAux_comp_coherence {a b c : B} :
    ∀ (p : PathHom B a b) (q : PathHom B b c) (z : PathBicat B) (k : PathHom B a z.val),
      (pathAdjAux hB (pcomp p q) z).homEquiv ((pathRAux hB p z.val ⋙ pathRAux hB q z.val).obj k) k
        ((Bicategory.associator (B := PathBicat B) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
            p q ((pathRAux hB p z.val ⋙ pathRAux hB q z.val).obj k)).hom ≫
          ((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k) =
        (eqToIso (pathRAux_comp hB p q z.val)).hom.app k
  | .nil a, q, z, k => by
    have hcounit : ((pathAdjAux hB q z).comp (pathAdjAux hB (PathHom.nil a) z)).counit.app k =
        (pathAdjAux hB q z).counit.app k := by
      rw [Adjunction.comp_counit_app]
      exact Category.comp_id _
    have harg : (Bicategory.associator (B := PathBicat B) (a := ⟨a⟩) (b := ⟨a⟩) (c := ⟨c⟩) (d := z)
        (PathHom.nil a) q ((pathRAux hB (PathHom.nil a) z.val ⋙ pathRAux hB q z.val).obj k)).hom ≫
          ((pathAdjAux hB q z).comp (pathAdjAux hB (PathHom.nil a) z)).counit.app k =
        (pathAdjAux hB q z).counit.app k := by
      simp only [Bicategory.associator, eqToIso.hom]
      exact (Category.id_comp _).trans hcounit
    have h1 : (pathAdjAux hB q z).homEquiv ((pathRAux hB q z.val).obj k) k
        ((pathAdjAux hB q z).counit.app k) = 𝟙 ((pathRAux hB q z.val).obj k) := by
      rw [Adjunction.homEquiv_unit]
      exact (pathAdjAux hB q z).right_triangle_components k
    have h2 : (eqToIso (pathRAux_comp hB (.nil a) q z.val)).hom.app k =
        𝟙 ((pathRAux hB q z.val).obj k) := by
      simp [eqToIso, eqToHom_app]
      rfl
    exact ((congrArg ((pathAdjAux hB q z).homEquiv ((pathRAux hB q z.val).obj k) k) harg).trans h1).trans
      h2.symm
  | .cons (b := b') f p, q, z, k => by
    let k' : PathHom B b' z.val := (R1 hB f z.val).obj k
    let x := (pathRAux hB p z.val ⋙ pathRAux hB q z.val).obj k'
    have hassoc : (Bicategory.associator (B := PathBicat B) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
        (PathHom.cons f p) q x).hom =
        (precomp1 f z.val).map (Bicategory.associator (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨b⟩)
          (c := ⟨c⟩) (d := z) p q x).hom := by
      have aux : ∀ {u v : ({ val := b' } : PathBicat B) ⟶ z} (h : u = v),
          @eqToHom (({ val := a } : PathBicat B) ⟶ z) _ _ _ (congrArg (PathHom.cons f) h) =
            (precomp1 f z.val).map (@eqToHom (({ val := b' } : PathBicat B) ⟶ z) _ _ _ h) := by
        intro u v h
        cases h
        exact ((precomp1 f z.val).map_id u).symm
      simp only [Bicategory.associator, eqToIso.hom]
      exact aux (pcomp_assoc p q x)
    have hcounit : ((pathAdjAux hB q z).comp (pathAdjAux hB (PathHom.cons f p) z)).counit.app k =
        (precomp1 f z.val).map (((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k') ≫
          (adj1 hB f z.val).counit.app k := by
      rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app, pathAdjAux_counit_cons]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (adj1 hB f z.val).counit.app k)
          ((precomp1 f z.val).map_comp _ _).symm)
    have harg : (Bicategory.associator (B := PathBicat B) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
        (PathHom.cons f p) q x).hom ≫
          ((pathAdjAux hB q z).comp (pathAdjAux hB (PathHom.cons f p) z)).counit.app k =
        (precomp1 f z.val).map ((Bicategory.associator (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨b⟩)
              (c := ⟨c⟩) (d := z) p q x).hom ≫
            ((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k') ≫
          (adj1 hB f z.val).counit.app k := by
      rw [hassoc, hcounit]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (adj1 hB f z.val).counit.app k)
          ((precomp1 f z.val).map_comp _ _).symm)
    have hnat : (adj1 hB f z.val).homEquiv
        ((precomp (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨c⟩) (pcomp p q) z).obj x) k
        ((precomp1 f z.val).map ((Bicategory.associator (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨b⟩)
              (c := ⟨c⟩) (d := z) p q x).hom ≫
            ((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k') ≫
          (adj1 hB f z.val).counit.app k) =
        (Bicategory.associator (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
            p q x).hom ≫
          ((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k' := by
      rw [Adjunction.homEquiv_naturality_left]
      have hc : (adj1 hB f z.val).homEquiv k' k ((adj1 hB f z.val).counit.app k) = 𝟙 k' := by
        rw [Adjunction.homEquiv_unit]
        exact (adj1 hB f z.val).right_triangle_components k
      exact (congrArg (((Bicategory.associator (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨b⟩)
            (c := ⟨c⟩) (d := z) p q x).hom ≫
          ((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k') ≫ ·) hc).trans
        (Category.comp_id _)
    have hstep : (pathAdjAux hB (pcomp p q) z).homEquiv x k'
        ((adj1 hB f z.val).homEquiv
          ((precomp (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨c⟩) (pcomp p q) z).obj x) k
          ((Bicategory.associator (B := PathBicat B) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
              (PathHom.cons f p) q x).hom ≫
            ((pathAdjAux hB q z).comp (pathAdjAux hB (PathHom.cons f p) z)).counit.app k)) =
        (pathAdjAux hB (pcomp p q) z).homEquiv x k'
          ((Bicategory.associator (B := PathBicat B) (a := ⟨b'⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
              p q x).hom ≫
            ((pathAdjAux hB q z).comp (pathAdjAux hB p z)).counit.app k') := by
      congr 1
      exact (congrArg ((adj1 hB f z.val).homEquiv _ k) harg).trans hnat
    change (pathAdjAux hB (PathHom.cons f (pcomp p q)) z).homEquiv x k
        ((Bicategory.associator (B := PathBicat B) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := z)
            (PathHom.cons f p) q x).hom ≫
          ((pathAdjAux hB q z).comp (pathAdjAux hB (PathHom.cons f p) z)).counit.app k) =
      (eqToIso (pathRAux_comp hB (.cons f p) q z.val)).hom.app k
    rw [pathAdjAux_homEquiv_cons]
    refine hstep.trans ((pathAdjAux_comp_coherence p q z k').trans ?_)
    simp [eqToIso, eqToHom_app]
    rfl

lemma strictlyRightClosed_pathBicat (hB : RightClosed B) : StrictlyRightClosed (PathBicat B) := by
  refine ⟨fun f z => pathR hB f z, fun f z => pathAdj hB f z, ?_, ?_⟩
  · intro ⟨a⟩ z
    refine ⟨rfl, fun k => ?_⟩
    have h1 : (pathAdj hB (𝟙 { val := a }) z).homEquiv k k (λ_ k).hom = 𝟙 k := by
      let u : (S_mo_384923.precomp (B := PathBicat B) (𝟙 { val := a }) z).obj k ⟶ k := (λ_ k).hom
      change (pathAdj hB (𝟙 { val := a }) z).homEquiv k k u = 𝟙 k
      rw [Adjunction.homEquiv_unit]
      change (pathAdjAux hB (PathHom.nil a) z).unit.app k ≫
          (pathRAux hB (PathHom.nil a) z.val).map (𝟙 k) = 𝟙 k
      exact Category.id_comp (𝟙 k)
    have h2 : (eqToIso (rfl : 𝟭 ({ val := a } ⟶ z) = pathR hB (𝟙 { val := a }) z)).hom.app k =
        𝟙 k := by
      simp
    exact h1.trans h2.symm
  · intro a b c z p q
    exact ⟨pathRAux_comp hB p q z.val, fun k => pathAdjAux_comp_coherence hB p q z k⟩

end RightClosed

end PathBicat

end OMA.P_mo_384923

theorem OMA.solution : type_of% @OMA.S_mo_384923.main := by
  intro B _ hB
  exact ⟨OMA.P_mo_384923.PathBicat B, OMA.P_mo_384923.pathBicatBicategory,
    ⟨OMA.P_mo_384923.pathBicatStrict⟩,
    OMA.P_mo_384923.strictlyRightClosed_pathBicat hB,
    OMA.P_mo_384923.biequivalent_pathBicat⟩
