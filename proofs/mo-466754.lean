import OMAStatements.S_mo_466754

namespace OMA.P_mo_466754

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_466754

universe u

abbrev Diagram := Boolᵒᵖ ⥤ Type u

abbrev src : Boolᵒᵖ := op true
abbrev dst : Boolᵒᵖ := op false

def edge : src ⟶ dst := (homOfLE (show false ≤ true by decide)).op

lemma noBack (f : dst ⟶ src) : False :=
  (show ¬ (true ≤ false) by decide) (leOfHom f.unop)

def arrowObj (A B : Type u) : Boolᵒᵖ → Type u
  | ⟨true⟩ => A
  | ⟨false⟩ => B

def arrowMap {A B : Type u} (p : A ⟶ B) :
    {i j : Boolᵒᵖ} → (i ⟶ j) → (arrowObj A B i ⟶ arrowObj A B j)
  | ⟨false⟩, ⟨false⟩, _ => 𝟙 B
  | ⟨false⟩, ⟨true⟩, f => (noBack f).elim
  | ⟨true⟩, ⟨false⟩, _ => p
  | ⟨true⟩, ⟨true⟩, _ => 𝟙 A

def arrow {A B : Type u} (p : A ⟶ B) : Diagram where
  obj := arrowObj A B
  map := arrowMap p
  map_id := by
    rintro ⟨i⟩
    cases i <;> rfl
  map_comp := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ f g
    cases i <;> cases j <;> cases k
    all_goals first
      | exact (noBack f).elim
      | exact (noBack g).elim
      | rfl
      | exact (Category.id_comp p).symm
      | exact (Category.comp_id p).symm

def outOfArrow {A B : Type u} {p : A ⟶ B} {F : Diagram}
    (a : A ⟶ F.obj src) (b : B ⟶ F.obj dst)
    (square : p ≫ b = a ≫ F.map edge) : arrow p ⟶ F where
  app
    | ⟨true⟩ => a
    | ⟨false⟩ => b
  naturality := by
    rintro ⟨i⟩ ⟨j⟩ f
    cases i <;> cases j
    · change 𝟙 B ≫ b = b ≫ F.map f
      rw [show f = 𝟙 dst from Subsingleton.elim _ _, F.map_id,
        Category.id_comp, Category.comp_id]
    · exact (noBack f).elim
    · change p ≫ b = a ≫ F.map f
      rwa [show f = edge from Subsingleton.elim _ _]
    · change 𝟙 A ≫ a = a ≫ F.map f
      rw [show f = 𝟙 src from Subsingleton.elim _ _, F.map_id,
        Category.id_comp, Category.comp_id]

lemma diagrams_ext {F G : Diagram.{u}} {f g : F ⟶ G}
    (hs : f.app src = g.app src) (ht : f.app dst = g.app dst) : f = g := by
  apply NatTrans.ext
  funext i
  rcases i with ⟨i⟩
  cases i
  · exact ht
  · exact hs

abbrev diag : Type u ⥤ Diagram := Functor.const Boolᵒᵖ

def fromConst {X : Type u} {F : Diagram} (a : X ⟶ F.obj src) : diag.obj X ⟶ F where
  app
    | ⟨true⟩ => a
    | ⟨false⟩ => a ≫ F.map edge
  naturality := by
    rintro ⟨i⟩ ⟨j⟩ f
    cases i <;> cases j
    · change 𝟙 X ≫ (a ≫ F.map edge) = (a ≫ F.map edge) ≫ F.map f
      rw [show f = 𝟙 dst from Subsingleton.elim _ _, F.map_id,
        Category.id_comp, Category.comp_id]
    · exact (noBack f).elim
    · change 𝟙 X ≫ (a ≫ F.map edge) = a ≫ F.map f
      rw [show f = edge from Subsingleton.elim _ _, Category.id_comp]
    · change 𝟙 X ≫ a = a ≫ F.map f
      rw [show f = 𝟙 src from Subsingleton.elim _ _, F.map_id,
        Category.id_comp, Category.comp_id]

def projection (X : Type u) : (X × Bool) ⟶ X := TypeCat.ofHom Prod.fst

def root : Type u ⥤ Diagram where
  obj X := arrow (projection X)
  map f := outOfArrow (TypeCat.ofHom fun x => (f x.1, x.2)) f rfl
  map_id _ := diagrams_ext rfl rfl
  map_comp _ _ := diagrams_ext rfl rfl

def eta (X : Type u) : root.obj X ⟶ diag.obj X :=
  outOfArrow (projection X) (𝟙 X) rfl

instance (X : Type u) : Epi (eta X) where
  left_cancellation f g h := by
    apply diagrams_ext
    · apply TypeCat.homEquiv.injective
      funext x
      exact congrArg (fun k : root.obj X ⟶ _ => k.app src (x, false)) h
    · exact NatTrans.congr_app h dst

def lift {X : Type u} {F : Diagram} (f : root.obj X ⟶ F) : diag.obj X ⟶ F :=
  fromConst (TypeCat.ofHom fun x => f.app src (x, false))

lemma factor {X : Type u} {F : Diagram} (hf : Function.Injective (F.map edge))
    (f : root.obj X ⟶ F) : eta X ≫ lift f = f := by
  have square (x : X × Bool) : f.app dst x.1 = F.map edge (f.app src x) :=
    congrArg (fun k : (X × Bool) ⟶ F.obj dst => k x) (f.naturality edge)
  apply diagrams_ext
  · apply TypeCat.homEquiv.injective
    funext x
    apply hf
    exact (square (x.1, false)).symm.trans (square x)
  · apply TypeCat.homEquiv.injective
    funext x
    exact (square (x, false)).symm

def relative : RelativeMonad root.{u} diag.{u} where
  unit := eta
  extend := lift
  extend_unit X := by
    apply (cancel_epi (eta X)).mp
    rw [factor (fun _ _ h => h), Category.comp_id]
  unit_extend f := factor (fun _ _ h => h) f
  extend_comp f g := by
    apply (cancel_epi (eta _)).mp
    rw [factor (fun _ _ h => h), ← Category.assoc, factor (fun _ _ h => h)]
  map_eq f := by
    apply (cancel_epi (eta _)).mp
    rw [factor (fun _ _ h => h)]
    exact diagrams_ext rfl rfl

abbrev Alg := relative.{u}.Algebra

def makeAlg (F : Diagram.{u}) (hf : Function.Injective (F.map edge)) : Alg.{u} where
  carrier := F
  action := lift
  unit_action := factor hf
  action_comp {X Y} f g := by
    apply (cancel_epi (eta X)).mp
    change eta X ≫ lift (f ≫ lift g) = eta X ≫ (lift f ≫ lift g)
    rw [factor hf, ← Category.assoc, factor (fun _ _ h => h)]

def underlying {A B : Alg.{u}} (f : A ⟶ B) : A.carrier ⟶ B.carrier := f.val

lemma algHom_ext {A B : Alg.{u}} {f g : A ⟶ B} (h : underlying f = underlying g) :
    f = g := Subtype.ext h

def makeHom {A B : Alg.{u}} (f : A.carrier ⟶ B.carrier) : A ⟶ B :=
  ⟨f, by
    intro X g
    have : Epi (relative.unit X) := inferInstanceAs (Epi (eta X))
    apply (cancel_epi (relative.unit X)).mp
    change relative.unit X ≫ (A.action g ≫ f) = relative.unit X ≫ B.action (g ≫ f)
    rw [← Category.assoc, A.unit_action, B.unit_action]⟩

lemma alg_injective (A : Alg.{u}) : Function.Injective (A.carrier.map edge) := by
  intro x y h
  let f : root.obj PUnit ⟶ A.carrier :=
    outOfArrow (TypeCat.ofHom fun z : PUnit × Bool => if z.2 then y else x)
      (TypeCat.ofHom fun _ : PUnit => A.carrier.map edge x) (by
        apply TypeCat.homEquiv.injective
        funext z
        rcases z with ⟨z, flag⟩
        cases flag
        · rfl
        · exact h)
  have hu (b : Bool) :
      (A.action f).app src PUnit.unit = f.app src (PUnit.unit, b) :=
    congrArg (fun k : root.obj PUnit ⟶ A.carrier => k.app src (PUnit.unit, b))
      (A.unit_action f)
  exact (hu false).symm.trans (hu true)

def emptyMark : Alg.{u} :=
  makeAlg (arrow (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit)))
    (by intro x; exact x.elim)

def fullMark : Alg.{u} :=
  makeAlg (diag.obj PUnit) (fun _ _ h => h)

def inclusion : emptyMark.{u} ⟶ fullMark.{u} :=
  makeHom (outOfArrow (TypeCat.ofHom PEmpty.elim) (𝟙 PUnit) rfl)

instance : Mono inclusion.{u} where
  right_cancellation f g _ := by
    apply algHom_ext
    apply diagrams_ext
    · apply TypeCat.homEquiv.injective
      funext x
      exact (show PEmpty from (underlying f).app src x).elim
    · apply TypeCat.homEquiv.injective
      funext x
      exact @Subsingleton.elim PUnit _ _ _

instance : Epi inclusion.{u} where
  left_cancellation f g h := by
    have ht : (underlying f).app dst = (underlying g).app dst :=
      NatTrans.congr_app (congrArg underlying h) dst
    apply algHom_ext
    apply diagrams_ext
    · apply TypeCat.homEquiv.injective
      funext x
      apply alg_injective _
      exact (congrArg (fun k : PUnit ⟶ _ => k x) ((underlying f).naturality edge)).symm.trans
        ((congrArg (fun k : PUnit ⟶ _ => k x) ht).trans
          (congrArg (fun k : PUnit ⟶ _ => k x) ((underlying g).naturality edge)))
    · exact ht

lemma no_classifier : ¬ HasSubobjectClassifier Alg.{u} := by
  intro h
  have : HasSubobjectClassifier Alg.{u} := h
  have := isIso_of_mono_of_epi inclusion.{u}
  exact (show PEmpty from (underlying (inv inclusion.{u})).app src PUnit.unit).elim

lemma types_topos : IsElementaryTopos (Type u) := by
  refine ⟨inferInstance, ?_, inferInstance, ⟨inferInstance⟩⟩
  let e : ((Discrete PUnit.{u + 1})ᵒᵖ ⥤ Type u) ≌ Type u :=
    (Equivalence.congrLeft (E := Type u) (Discrete.opposite PUnit.{u + 1})).trans
      (Functor.equiv (C := Type u))
  exact ⟨⟨(Presheaf.classifier (Discrete PUnit.{u + 1})).ofEquivalence e⟩⟩

lemma diagrams_topos : IsElementaryTopos Diagram.{u} :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩

end OMA.P_mo_466754

open OMA.P_mo_466754 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466754.main) := by
  intro h
  exact no_classifier (h root diag relative types_topos diagrams_topos
    ⟨_, ⟨CategoryTheory.Limits.constLimAdj⟩⟩).2.1
