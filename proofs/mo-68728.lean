import OMAStatements.S_mo_68728

open OMA.S_mo_68728

namespace OMA.P_mo_68728

universe u

lemma castEq_heq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (val : P x y) :
    HEq (castEq hx hy val) val := by
  cases hx
  cases hy
  exact HEq.rfl

lemma castEq_rfl_castEq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (val : P x' y') :
    castEq hx hy (castEq hx.symm hy.symm val) = val := by
  cases hx
  cases hy
  rfl

lemma vcomp_heq {C : Strict2Cat.{u}} {a b : C.Obj}
    {f f' g g' h h' : C.Hom a b}
    (hf : f = f') (hg : g = g') (hh : h = h')
    {β : C.TwoCell g h} {β' : C.TwoCell g' h'}
    {α : C.TwoCell f g} {α' : C.TwoCell f' g'}
    (hβ : HEq β β') (hα : HEq α α') :
    HEq (C.str.vcomp β α) (C.str.vcomp β' α') := by
  cases hf
  cases hg
  cases hh
  cases (eq_of_heq hβ)
  cases (eq_of_heq hα)
  exact HEq.rfl

lemma hcomp_heq {C : Strict2Cat.{u}} {a b c : C.Obj}
    {g₀ g₀' g₁ g₁' : C.Hom b c} {f₀ f₀' f₁ f₁' : C.Hom a b}
    (hg₀ : g₀ = g₀') (hg₁ : g₁ = g₁') (hf₀ : f₀ = f₀') (hf₁ : f₁ = f₁')
    {β : C.TwoCell g₀ g₁} {β' : C.TwoCell g₀' g₁'}
    {α : C.TwoCell f₀ f₁} {α' : C.TwoCell f₀' f₁'}
    (hβ : HEq β β') (hα : HEq α α') :
    HEq (C.str.hcomp β α) (C.str.hcomp β' α') := by
  cases hg₀
  cases hg₁
  cases hf₀
  cases hf₁
  cases (eq_of_heq hβ)
  cases (eq_of_heq hα)
  exact HEq.rfl

lemma hcomp_id1_left_heq {C : Strict2Cat.{u}} {a b : C.Obj} {f g : C.Hom a b}
    (α : C.TwoCell f g) :
    HEq (C.str.hcomp (C.str.id2 (C.str.id1 b)) α) α :=
  HEq.trans (castEq_heq _ _ _).symm (heq_of_eq (C.str.hcomp_id1_left α))

lemma hcomp_id1_right_heq {C : Strict2Cat.{u}} {a b : C.Obj} {f g : C.Hom a b}
    (α : C.TwoCell f g) :
    HEq (C.str.hcomp α (C.str.id2 (C.str.id1 a))) α :=
  HEq.trans (castEq_heq _ _ _).symm (heq_of_eq (C.str.hcomp_id1_right α))

lemma hcomp_assoc_heq {C : Strict2Cat.{u}} {a b c d : C.Obj}
    {h h' : C.Hom c d} {g g' : C.Hom b c} {f f' : C.Hom a b}
    (γ : C.TwoCell h h') (β : C.TwoCell g g') (α : C.TwoCell f f') :
    HEq (C.str.hcomp (C.str.hcomp γ β) α) (C.str.hcomp γ (C.str.hcomp β α)) :=
  HEq.trans (castEq_heq _ _ _).symm (heq_of_eq (C.str.hcomp_assoc γ β α))

lemma vcomp_castEq_cancel {C : Strict2Cat.{u}} {a b : C.Obj}
    {f g g' h : C.Hom a b} (e : g = g')
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.str.vcomp (castEq e rfl β) (castEq rfl e α) = C.str.vcomp β α := by
  cases e
  rfl

lemma vcomp_castEq_left_push {C : Strict2Cat.{u}} {a b : C.Obj}
    {f g g' h h' : C.Hom a b} (eg : g = g') (eh : h = h')
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.str.vcomp (castEq eg eh β) (castEq rfl eg α) =
      castEq rfl eh (C.str.vcomp β α) := by
  cases eg
  cases eh
  rfl

lemma castEq_vcomp_right {C : Strict2Cat.{u}} {a b : C.Obj}
    {f g h h' : C.Hom a b} (eh : h = h')
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    castEq rfl eh (C.str.vcomp β α) = C.str.vcomp (castEq rfl eh β) α := by
  cases eh
  rfl

lemma castEq_vcomp_left {C : Strict2Cat.{u}} {a b : C.Obj}
    {f f' g h : C.Hom a b} (ef : f = f')
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    castEq ef rfl (C.str.vcomp β α) = C.str.vcomp β (castEq ef rfl α) := by
  cases ef
  rfl

lemma laxSliceHom_eq {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    (hmap : u.map = v.map) (hcell : HEq u.cell v.cell) : u = v := by
  cases u
  cases v
  dsimp at hmap hcell
  cases hmap
  cases (eq_of_heq hcell)
  rfl

lemma laxSliceTwoCell_eq_of_two {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    {α β : LaxSliceTwoCell C c u v} (h : α.two = β.two) : α = β := by
  cases α
  cases β
  dsimp at h
  cases h
  rfl

lemma laxSliceTwoCell_castEq_two {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y}
    (hu : u = u') (hv : v = v') (α : LaxSliceTwoCell C c u v) :
    (castEq hu hv α).two =
      castEq (congrArg LaxSliceHom.map hu) (congrArg LaxSliceHom.map hv) α.two := by
  cases hu
  cases hv
  rfl

lemma vcomp_castEq_mid_swap {C : Strict2Cat.{u}} {a b : C.Obj}
    {f g g' h h' : C.Hom a b} (eg : g = g') (eh : h = h')
    (β : C.TwoCell g' h) (α : C.TwoCell f g) :
    C.str.vcomp (castEq rfl eh β) (castEq rfl eg α) =
      C.str.vcomp (castEq eg.symm eh β) α := by
  cases eg
  cases eh
  rfl

lemma laxSlice_id1_comp1 (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceId1 C c Y) u = u := by
  apply laxSliceHom_eq (C.str.id1_comp1 u.map)
  dsimp [laxSliceComp1, laxSliceId1]
  refine HEq.trans
    (vcomp_heq rfl rfl (congrArg (C.str.comp1 Y.arrow) (C.str.id1_comp1 u.map))
      (β' := C.str.id2 (C.str.comp1 Y.arrow u.map)) (α' := u.cell) ?_ HEq.rfl) ?_
  · refine HEq.trans (castEq_heq _ _ _) ?_
    refine HEq.trans (hcomp_heq rfl (C.str.comp1_id1 Y.arrow) rfl rfl (castEq_heq _ _ _) HEq.rfl) ?_
    exact heq_of_eq (C.str.hcomp_id2 Y.arrow u.map)
  · exact heq_of_eq (C.str.id2_vcomp u.cell)

lemma laxSlice_comp1_id1 (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c u (laxSliceId1 C c X) = u := by
  apply laxSliceHom_eq (C.str.comp1_id1 u.map)
  dsimp [laxSliceComp1, laxSliceId1]
  refine HEq.trans
    (vcomp_heq rfl (C.str.comp1_id1 X.arrow) (congrArg (C.str.comp1 Y.arrow) (C.str.comp1_id1 u.map))
      (β' := u.cell) (α' := C.str.id2 X.arrow) ?_ (castEq_heq _ _ _)) ?_
  · exact HEq.trans (castEq_heq _ _ _) (hcomp_id1_right_heq u.cell)
  · exact heq_of_eq (C.str.vcomp_id2 u.cell)

lemma laxSlice_comp1_assoc (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y Z W : LaxSliceObj C c}
    (w : LaxSliceHom C c Z W) (v : LaxSliceHom C c Y Z) (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceComp1 C c w v) u =
      laxSliceComp1 C c w (laxSliceComp1 C c v u) := by
  apply laxSliceHom_eq (C.str.comp1_assoc w.map v.map u.map)
  dsimp [laxSliceComp1]
  have hinter :
      C.str.hcomp
          (C.str.vcomp
            (castEq rfl (C.str.comp1_assoc W.arrow w.map v.map)
              (C.str.hcomp w.cell (C.str.id2 v.map)))
            v.cell)
          (C.str.id2 u.map) =
        C.str.vcomp
          (C.str.hcomp
            (castEq rfl (C.str.comp1_assoc W.arrow w.map v.map)
              (C.str.hcomp w.cell (C.str.id2 v.map)))
            (C.str.id2 u.map))
          (C.str.hcomp v.cell (C.str.id2 u.map)) := by
    calc
      C.str.hcomp
          (C.str.vcomp
            (castEq rfl (C.str.comp1_assoc W.arrow w.map v.map)
              (C.str.hcomp w.cell (C.str.id2 v.map)))
            v.cell)
          (C.str.id2 u.map)
        = C.str.hcomp
            (C.str.vcomp
              (castEq rfl (C.str.comp1_assoc W.arrow w.map v.map)
                (C.str.hcomp w.cell (C.str.id2 v.map)))
              v.cell)
            (C.str.vcomp (C.str.id2 u.map) (C.str.id2 u.map)) := by
          rw [C.str.id2_vcomp]
      _ = C.str.vcomp
            (C.str.hcomp
              (castEq rfl (C.str.comp1_assoc W.arrow w.map v.map)
                (C.str.hcomp w.cell (C.str.id2 v.map)))
              (C.str.id2 u.map))
            (C.str.hcomp v.cell (C.str.id2 u.map)) :=
          C.str.interchange _ _ _ _
  rw [hinter]
  erw [castEq_vcomp_right]
  have hrhs :
      C.str.vcomp
          (castEq rfl (C.str.comp1_assoc W.arrow w.map (C.str.comp1 v.map u.map))
            (C.str.hcomp w.cell (C.str.id2 (C.str.comp1 v.map u.map))))
          (C.str.vcomp
            (castEq rfl (C.str.comp1_assoc Z.arrow v.map u.map)
              (C.str.hcomp v.cell (C.str.id2 u.map)))
            u.cell) =
        C.str.vcomp
          (C.str.vcomp
            (castEq (C.str.comp1_assoc Z.arrow v.map u.map).symm
              (C.str.comp1_assoc W.arrow w.map (C.str.comp1 v.map u.map))
              (C.str.hcomp w.cell (C.str.id2 (C.str.comp1 v.map u.map))))
            (C.str.hcomp v.cell (C.str.id2 u.map)))
          u.cell := by
    rw [← C.str.vcomp_assoc]
    rw [vcomp_castEq_mid_swap]
  refine HEq.trans ?_ (heq_of_eq hrhs.symm)
  refine vcomp_heq rfl rfl (congrArg (C.str.comp1 W.arrow) (C.str.comp1_assoc w.map v.map u.map)) ?_ HEq.rfl
  refine vcomp_heq rfl rfl (congrArg (C.str.comp1 W.arrow) (C.str.comp1_assoc w.map v.map u.map)) ?_ HEq.rfl
  refine HEq.trans (castEq_heq _ _ _) ?_
  refine HEq.trans ?_ (castEq_heq _ _ _).symm
  refine HEq.trans (hcomp_heq rfl (C.str.comp1_assoc W.arrow w.map v.map).symm rfl rfl (castEq_heq _ _ _) HEq.rfl) ?_
  refine HEq.trans (hcomp_assoc_heq w.cell (C.str.id2 v.map) (C.str.id2 u.map)) ?_
  rw [C.str.hcomp_id2]

lemma laxSlice_id2_coh (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) (C.str.id2 u.map)) u.cell = u.cell := by
  rw [C.str.hcomp_id2, C.str.id2_vcomp]

lemma laxSlice_vcomp_coh (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y : LaxSliceObj C c} {u v w : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v w) (α : LaxSliceTwoCell C c u v) :
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) (C.str.vcomp β.two α.two)) u.cell = w.cell := by
  have h :
      C.str.hcomp (C.str.id2 Y.arrow) (C.str.vcomp β.two α.two) =
        C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) β.two)
          (C.str.hcomp (C.str.id2 Y.arrow) α.two) := by
    calc
      C.str.hcomp (C.str.id2 Y.arrow) (C.str.vcomp β.two α.two)
        = C.str.hcomp (C.str.vcomp (C.str.id2 Y.arrow) (C.str.id2 Y.arrow))
            (C.str.vcomp β.two α.two) := by rw [C.str.id2_vcomp]
      _ = C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) β.two)
            (C.str.hcomp (C.str.id2 Y.arrow) α.two) := C.str.interchange _ _ _ _
  rw [h, C.str.vcomp_assoc, α.coh, β.coh]

lemma laxSlice_hcomp_coh (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z} {u u' : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v v') (α : LaxSliceTwoCell C c u u') :
    C.str.vcomp (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp β.two α.two))
        (laxSliceComp1 C c v u).cell =
      (laxSliceComp1 C c v' u').cell := by
  dsimp [laxSliceComp1]
  rw [← C.str.vcomp_assoc]
  rw [← C.str.hcomp_assoc (C.str.id2 Z.arrow) β.two α.two]
  rw [vcomp_castEq_left_push (C.str.comp1_assoc Z.arrow v.map u.map) (C.str.comp1_assoc Z.arrow v'.map u'.map)]
  have hinter :
      C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two)
          (C.str.hcomp v.cell (C.str.id2 u.map)) =
        C.str.vcomp (C.str.hcomp v'.cell (C.str.id2 u'.map))
          (C.str.hcomp (C.str.id2 Y.arrow) α.two) := by
    calc
      C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two)
          (C.str.hcomp v.cell (C.str.id2 u.map))
        = C.str.hcomp
            (C.str.vcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) v.cell)
            (C.str.vcomp α.two (C.str.id2 u.map)) := (C.str.interchange _ _ _ _).symm
      _ = C.str.hcomp v'.cell (C.str.vcomp (C.str.id2 u'.map) α.two) := by
          rw [β.coh, C.str.vcomp_id2, C.str.id2_vcomp]
      _ = C.str.hcomp (C.str.vcomp v'.cell (C.str.id2 Y.arrow))
            (C.str.vcomp (C.str.id2 u'.map) α.two) := by rw [C.str.vcomp_id2]
      _ = C.str.vcomp (C.str.hcomp v'.cell (C.str.id2 u'.map))
            (C.str.hcomp (C.str.id2 Y.arrow) α.two) := C.str.interchange _ _ _ _
  rw [hinter, castEq_vcomp_right, C.str.vcomp_assoc, α.coh]

def laxSliceStruct (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2CatStruct (LaxSliceObj C c) (LaxSliceHom C c) (LaxSliceTwoCell C c) where
  id1 := laxSliceId1 C c
  comp1 := laxSliceComp1 C c
  id1_comp1 := laxSlice_id1_comp1 C c
  comp1_id1 := laxSlice_comp1_id1 C c
  comp1_assoc := laxSlice_comp1_assoc C c
  id2 u := ⟨C.str.id2 u.map, laxSlice_id2_coh C c u⟩
  vcomp β α := ⟨C.str.vcomp β.two α.two, laxSlice_vcomp_coh C c β α⟩
  id2_vcomp α := laxSliceTwoCell_eq_of_two (C.str.id2_vcomp α.two)
  vcomp_id2 α := laxSliceTwoCell_eq_of_two (C.str.vcomp_id2 α.two)
  vcomp_assoc γ β α := laxSliceTwoCell_eq_of_two (C.str.vcomp_assoc γ.two β.two α.two)
  hcomp β α := ⟨C.str.hcomp β.two α.two, laxSlice_hcomp_coh C c β α⟩
  hcomp_id2 v u := laxSliceTwoCell_eq_of_two (C.str.hcomp_id2 v.map u.map)
  interchange β₂ β₁ α₂ α₁ := laxSliceTwoCell_eq_of_two (C.str.interchange β₂.two β₁.two α₂.two α₁.two)
  hcomp_id1_left α := by
    apply laxSliceTwoCell_eq_of_two
    rw [laxSliceTwoCell_castEq_two]
    exact C.str.hcomp_id1_left α.two
  hcomp_id1_right α := by
    apply laxSliceTwoCell_eq_of_two
    rw [laxSliceTwoCell_castEq_two]
    exact C.str.hcomp_id1_right α.two
  hcomp_assoc γ β α := by
    apply laxSliceTwoCell_eq_of_two
    rw [laxSliceTwoCell_castEq_two]
    exact C.str.hcomp_assoc γ.two β.two α.two

lemma strict2Functor_eq {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    (hObj : ∀ x, F.mapObj x = G.mapObj x)
    (hHom : ∀ {a b} (f : A.Hom a b), HEq (F.mapHom f) (G.mapHom f))
    (hTwo : ∀ {a b} {f g : A.Hom a b} (α : A.TwoCell f g), HEq (F.mapTwo α) (G.mapTwo α)) :
    F = G := by
  have h1 : F.mapObj = G.mapObj := funext hObj
  cases F with
  | mk mapObj1 mapHom1 mid11 mcomp11 mapTwo1 mid21 mvcomp1 mhcomp1 =>
    cases G with
    | mk mapObj2 mapHom2 mid12 mcomp12 mapTwo2 mid22 mvcomp2 mhcomp2 =>
      dsimp at h1 hHom hTwo
      subst h1
      have h2 : @mapHom1 = @mapHom2 := by
        funext a b f
        exact eq_of_heq (hHom f)
      subst h2
      have h3 : @mapTwo1 = @mapTwo2 := by
        funext a b f g α
        exact eq_of_heq (hTwo α)
      subst h3
      rfl

section LaxCommaIso

abbrev ofCommaObj {C : Strict2Cat.{u}} {c : C.Obj}
    (X : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)) : LaxSliceObj C c :=
  ⟨X.left, X.hom⟩

abbrev toCommaObj {C : Strict2Cat.{u}} (c : C.Obj)
    (X : LaxSliceObj C c) : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c) :=
  ⟨X.dom, PUnit.unit, X.arrow⟩

def ofCommaHom {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    (u : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y) :
    LaxSliceHom C c (ofCommaObj X) (ofCommaObj Y) :=
  ⟨u.mapLeft, castEq (C.str.id1_comp1 X.hom) rfl u.cell⟩

def toCommaHom {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    (u : LaxSliceHom C c (ofCommaObj X) (ofCommaObj Y)) :
    LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y :=
  ⟨u.map, PUnit.unit, castEq (C.str.id1_comp1 X.hom).symm rfl u.cell⟩

lemma ofCommaHom_toCommaHom {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    (u : LaxSliceHom C c (ofCommaObj X) (ofCommaObj Y)) :
    ofCommaHom (toCommaHom u) = u := by
  refine laxSliceHom_eq rfl ?_
  exact heq_of_eq (castEq_rfl_castEq (C.str.id1_comp1 X.hom) rfl u.cell)

lemma toCommaHom_ofCommaHom {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    (u : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y) :
    toCommaHom (ofCommaHom u) = u := by
  cases u with
  | mk mapLeft mapRight cell =>
    cases mapRight
    dsimp [toCommaHom, ofCommaHom]
    congr 1
    exact castEq_rfl_castEq (C.str.id1_comp1 X.hom).symm rfl cell

lemma commaHom_eq_of_slice {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    (h : ofCommaHom u = ofCommaHom v) : u = v := by
  rw [← toCommaHom_ofCommaHom u, ← toCommaHom_ofCommaHom v, h]

lemma commaTwoCell_eq_of_twoLeft {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    {α β : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v}
    (h : α.twoLeft = β.twoLeft) : α = β := by
  cases α with
  | mk l1 r1 c1 =>
    cases β with
    | mk l2 r2 c2 =>
      dsimp at h
      cases h
      cases r1
      cases r2
      rfl

lemma comma_coh_rhs_eq {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    (v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y)
    (r : PUnit) :
    C.str.vcomp v.cell
        (C.str.hcomp ((const2Functor unit2Cat C c).mapTwo r) (C.str.id2 X.hom)) =
      v.cell := by
  dsimp [const2Functor]
  rw [C.str.hcomp_id2, C.str.vcomp_id2]

def ofCommaTwo {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    (θ : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v) :
    LaxSliceTwoCell C c (ofCommaHom u) (ofCommaHom v) where
  two := θ.twoLeft
  coh := by
    have hcoh := θ.coh
    erw [comma_coh_rhs_eq v θ.twoRight] at hcoh
    dsimp [ofCommaHom]
    apply eq_of_heq
    refine HEq.trans (vcomp_heq (C.str.id1_comp1 X.hom).symm rfl rfl HEq.rfl (castEq_heq (C.str.id1_comp1 X.hom) rfl u.cell)) ?_
    exact HEq.trans (heq_of_eq hcoh) (castEq_heq (C.str.id1_comp1 X.hom) rfl v.cell).symm

def toCommaTwo {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    (θ : LaxSliceTwoCell C c (ofCommaHom u) (ofCommaHom v)) :
    LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v where
  twoLeft := θ.two
  twoRight := PUnit.unit
  coh := by
    erw [comma_coh_rhs_eq v PUnit.unit]
    dsimp [ofCommaHom] at θ
    apply eq_of_heq
    refine HEq.trans (vcomp_heq (C.str.id1_comp1 X.hom) rfl rfl HEq.rfl (castEq_heq (C.str.id1_comp1 X.hom) rfl u.cell).symm) ?_
    exact HEq.trans (heq_of_eq θ.coh) (castEq_heq (C.str.id1_comp1 X.hom) rfl v.cell)

lemma comma_castEq_twoLeft {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    {u u' v v' : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    (hu : u = u') (hv : v = v')
    (α : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v) :
    (castEq hu hv α).twoLeft =
      castEq (congrArg LaxCommaHom.mapLeft hu) (congrArg LaxCommaHom.mapLeft hv) α.twoLeft := by
  cases hu
  cases hv
  rfl

def laxCommaStruct (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2CatStruct
      (LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c))
      (LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c))
      (LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c)) where
  id1 X := toCommaHom (laxSliceId1 C c (ofCommaObj X))
  comp1 v u := toCommaHom (laxSliceComp1 C c (ofCommaHom v) (ofCommaHom u))
  id1_comp1 u := by
    apply commaHom_eq_of_slice
    rw [ofCommaHom_toCommaHom, ofCommaHom_toCommaHom]
    exact laxSlice_id1_comp1 C c (ofCommaHom u)
  comp1_id1 u := by
    apply commaHom_eq_of_slice
    rw [ofCommaHom_toCommaHom, ofCommaHom_toCommaHom]
    exact laxSlice_comp1_id1 C c (ofCommaHom u)
  comp1_assoc w v u := by
    apply commaHom_eq_of_slice
    rw [ofCommaHom_toCommaHom, ofCommaHom_toCommaHom, ofCommaHom_toCommaHom, ofCommaHom_toCommaHom]
    exact laxSlice_comp1_assoc C c (ofCommaHom w) (ofCommaHom v) (ofCommaHom u)
  id2 {a b} u :=
    { twoLeft := C.str.id2 u.mapLeft
      twoRight := PUnit.unit
      coh := by
        erw [comma_coh_rhs_eq u PUnit.unit]
        have h := laxSlice_id2_coh C c (ofCommaHom u)
        apply eq_of_heq
        refine HEq.trans (vcomp_heq (C.str.id1_comp1 a.hom) rfl rfl HEq.rfl (castEq_heq (C.str.id1_comp1 a.hom) rfl u.cell).symm) ?_
        exact HEq.trans (heq_of_eq h) (castEq_heq (C.str.id1_comp1 a.hom) rfl u.cell) }
  vcomp {a b f g hh} β α :=
    { twoLeft := C.str.vcomp β.twoLeft α.twoLeft
      twoRight := PUnit.unit
      coh := by
        erw [comma_coh_rhs_eq _ PUnit.unit]
        have h := laxSlice_vcomp_coh C c (ofCommaTwo β) (ofCommaTwo α)
        apply eq_of_heq
        refine HEq.trans (vcomp_heq (C.str.id1_comp1 a.hom) rfl rfl HEq.rfl (castEq_heq (C.str.id1_comp1 a.hom) rfl f.cell).symm) ?_
        exact HEq.trans (heq_of_eq h) (castEq_heq (C.str.id1_comp1 a.hom) rfl hh.cell) }
  id2_vcomp α := commaTwoCell_eq_of_twoLeft (C.str.id2_vcomp α.twoLeft)
  vcomp_id2 α := commaTwoCell_eq_of_twoLeft (C.str.vcomp_id2 α.twoLeft)
  vcomp_assoc γ β α := commaTwoCell_eq_of_twoLeft (C.str.vcomp_assoc γ.twoLeft β.twoLeft α.twoLeft)
  hcomp {X Y Z v v' u u'} β α :=
    { twoLeft := C.str.hcomp β.twoLeft α.twoLeft
      twoRight := PUnit.unit
      coh := by
        erw [comma_coh_rhs_eq _ PUnit.unit]
        have h := laxSlice_hcomp_coh C c (ofCommaTwo β) (ofCommaTwo α)
        dsimp [toCommaHom]
        apply eq_of_heq
        refine HEq.trans (vcomp_heq (C.str.id1_comp1 X.hom) rfl rfl HEq.rfl (castEq_heq (C.str.id1_comp1 X.hom).symm rfl _)) ?_
        exact HEq.trans (heq_of_eq h) (castEq_heq (C.str.id1_comp1 X.hom).symm rfl _).symm }
  hcomp_id2 v u := commaTwoCell_eq_of_twoLeft (C.str.hcomp_id2 v.mapLeft u.mapLeft)
  interchange β₂ β₁ α₂ α₁ := commaTwoCell_eq_of_twoLeft (C.str.interchange β₂.twoLeft β₁.twoLeft α₂.twoLeft α₁.twoLeft)
  hcomp_id1_left α := by
    apply commaTwoCell_eq_of_twoLeft
    rw [comma_castEq_twoLeft]
    exact C.str.hcomp_id1_left α.twoLeft
  hcomp_id1_right α := by
    apply commaTwoCell_eq_of_twoLeft
    rw [comma_castEq_twoLeft]
    exact C.str.hcomp_id1_right α.twoLeft
  hcomp_assoc γ β α := by
    apply commaTwoCell_eq_of_twoLeft
    rw [comma_castEq_twoLeft]
    exact C.str.hcomp_assoc γ.twoLeft β.twoLeft α.twoLeft

def laxSliceToComma (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2Functor
      ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩
      ⟨LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c),
       LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c),
       LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c),
       laxCommaStruct C c⟩ where
  mapObj := toCommaObj c
  mapHom u := toCommaHom u
  map_id1 _ := rfl
  map_comp1 {X Y Z} v u := by
    apply commaHom_eq_of_slice
    dsimp [laxCommaStruct, laxSliceStruct]
    have h1 := ofCommaHom_toCommaHom (X := toCommaObj c X) (Y := toCommaObj c Z) (laxSliceComp1 C c v u)
    have h2 := ofCommaHom_toCommaHom (X := toCommaObj c Y) (Y := toCommaObj c Z) v
    have h3 := ofCommaHom_toCommaHom (X := toCommaObj c X) (Y := toCommaObj c Y) u
    rw [h1, h2, h3]
    exact h1.symm
  mapTwo {X Y u v} θ :=
    { twoLeft := θ.two
      twoRight := PUnit.unit
      coh := by
        erw [comma_coh_rhs_eq (X := toCommaObj c X) (Y := toCommaObj c Y) (toCommaHom v) PUnit.unit]
        dsimp [toCommaHom]
        apply eq_of_heq
        refine HEq.trans (vcomp_heq (C.str.id1_comp1 X.arrow) rfl rfl HEq.rfl (castEq_heq (C.str.id1_comp1 X.arrow).symm rfl u.cell)) ?_
        exact HEq.trans (heq_of_eq θ.coh) (castEq_heq (C.str.id1_comp1 X.arrow).symm rfl v.cell).symm }
  map_id2 _ := commaTwoCell_eq_of_twoLeft rfl
  map_vcomp _ _ := commaTwoCell_eq_of_twoLeft rfl
  map_hcomp _ _ := by
    apply commaTwoCell_eq_of_twoLeft
    rw [comma_castEq_twoLeft]
    rfl

lemma castEq_laxSliceTwoCell_two_heq {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y}
    (hu : u = u') (hv : v = v') (α : LaxSliceTwoCell C c u v) :
    HEq (castEq (P := fun a b => LaxSliceTwoCell C c a b) hu hv α).two α.two := by
  cases hu
  cases hv
  exact HEq.rfl

def commaToLaxSlice (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2Functor
      ⟨LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c),
       LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c),
       LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c),
       laxCommaStruct C c⟩
      ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩ where
  mapObj := ofCommaObj
  mapHom := ofCommaHom
  map_id1 X := ofCommaHom_toCommaHom (laxSliceId1 C c (ofCommaObj X))
  map_comp1 v u := ofCommaHom_toCommaHom (laxSliceComp1 C c (ofCommaHom v) (ofCommaHom u))
  mapTwo := ofCommaTwo
  map_id2 _ := laxSliceTwoCell_eq_of_two rfl
  map_vcomp _ _ := laxSliceTwoCell_eq_of_two rfl
  map_hcomp {X Y Z g g' f f'} β α := by
    apply laxSliceTwoCell_eq_of_two
    apply eq_of_heq
    dsimp [laxCommaStruct, laxSliceStruct]
    exact castEq_laxSliceTwoCell_two_heq _ _ _

lemma laxSliceTwoCell_heq_of_two {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y}
    (hu : u = u') (hv : v = v')
    {α : LaxSliceTwoCell C c u v} {β : LaxSliceTwoCell C c u' v'}
    (htwo : HEq α.two β.two) : HEq α β := by
  cases hu
  cases hv
  exact heq_of_eq (laxSliceTwoCell_eq_of_two (eq_of_heq htwo))

lemma laxCommaTwoCell_heq_of_twoLeft {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)}
    {u u' v v' : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    (hu : u = u') (hv : v = v')
    {α : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v}
    {β : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u' v'}
    (htwo : HEq α.twoLeft β.twoLeft) : HEq α β := by
  cases hu
  cases hv
  exact heq_of_eq (commaTwoCell_eq_of_twoLeft (eq_of_heq htwo))

def laxSliceIsoComma (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2Iso
      ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩
      ⟨LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c),
       LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c),
       LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c),
       laxCommaStruct C c⟩ where
  toFun := laxSliceToComma C c
  invFun := commaToLaxSlice C c
  left_inv := by
    apply strict2Functor_eq
    · intro X; rfl
    · intro X Y u
      dsimp [comp2Functor, id2Functor, laxSliceToComma, commaToLaxSlice]
      exact heq_of_eq (ofCommaHom_toCommaHom (X := toCommaObj c X) (Y := toCommaObj c Y) u)
    · intro X Y u v θ
      dsimp [comp2Functor, id2Functor, laxSliceToComma, commaToLaxSlice, ofCommaTwo]
      exact laxSliceTwoCell_heq_of_two
        (ofCommaHom_toCommaHom (X := toCommaObj c X) (Y := toCommaObj c Y) u)
        (ofCommaHom_toCommaHom (X := toCommaObj c X) (Y := toCommaObj c Y) v)
        HEq.rfl
  right_inv := by
    apply strict2Functor_eq
    · intro X
      cases X with
      | mk left right hom => cases right; rfl
    · intro X Y u
      dsimp [comp2Functor, id2Functor, laxSliceToComma, commaToLaxSlice, toCommaObj, ofCommaObj]
      have h1 : (⟨X.left, PUnit.unit, X.hom⟩ : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)) = X := by
        cases X with | mk _ r _ => cases r; rfl
      have h2 : (⟨Y.left, PUnit.unit, Y.hom⟩ : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)) = Y := by
        cases Y with | mk _ r _ => cases r; rfl
      cases h1
      cases h2
      exact heq_of_eq (toCommaHom_ofCommaHom u)
    · intro X Y u v θ
      dsimp [comp2Functor, id2Functor, laxSliceToComma, commaToLaxSlice, toCommaObj, ofCommaObj]
      have h1 : (⟨X.left, PUnit.unit, X.hom⟩ : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)) = X := by
        cases X with | mk _ r _ => cases r; rfl
      have h2 : (⟨Y.left, PUnit.unit, Y.hom⟩ : LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)) = Y := by
        cases Y with | mk _ r _ => cases r; rfl
      cases h1
      cases h2
      exact laxCommaTwoCell_heq_of_twoLeft (toCommaHom_ofCommaHom u) (toCommaHom_ofCommaHom v) HEq.rfl

end LaxCommaIso

section UniversalProperty

def functorToCone {X C : Strict2Cat.{u}} {c : C.Obj}
    (K : Strict2Functor X ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩) :
    (F : Strict2Functor X C) × LaxCone X C c F :=
  let F : Strict2Functor X C :=
    { mapObj := fun x => (K.mapObj x).dom
      mapHom := fun h => (K.mapHom h).map
      map_id1 := fun x => congrArg LaxSliceHom.map (K.map_id1 x)
      map_comp1 := fun k h => congrArg LaxSliceHom.map (K.map_comp1 k h)
      mapTwo := fun θ => (K.mapTwo θ).two
      map_id2 := fun f => congrArg LaxSliceTwoCell.two (K.map_id2 f)
      map_vcomp := fun β α => congrArg LaxSliceTwoCell.two (K.map_vcomp β α)
      map_hcomp := fun {a b c' g g' f f'} β α => by
        have h := congrArg LaxSliceTwoCell.two (K.map_hcomp β α)
        rw [laxSliceTwoCell_castEq_two] at h
        exact h }
  let cone : LaxCone X C c F :=
    { leg := fun x => (K.mapObj x).arrow
      cell := fun h => (K.mapHom h).cell
      cell_id1 := fun x => by
        have hid := K.map_id1 x
        apply eq_of_heq
        refine HEq.trans (castEq_heq _ _ _) ?_
        have hcell : HEq (K.mapHom (X.str.id1 x)).cell (laxSliceId1 C c (K.mapObj x)).cell := by
          rw [hid]
          exact HEq.rfl
        exact HEq.trans hcell
          (castEq_heq rfl (C.str.comp1_id1 (K.mapObj x).arrow).symm (C.str.id2 (K.mapObj x).arrow))
      cell_comp1 := fun {x y z} k h => by
        have hcomp := K.map_comp1 k h
        apply eq_of_heq
        refine HEq.trans (castEq_heq _ _ _) ?_
        have hcell : HEq (K.mapHom (X.str.comp1 k h)).cell
            (laxSliceComp1 C c (K.mapHom k) (K.mapHom h)).cell := by
          rw [hcomp]
          exact HEq.rfl
        exact hcell
      cell_two := fun θ => (K.mapTwo θ).coh }
  ⟨F, cone⟩

def coneToFunctor {X C : Strict2Cat.{u}} {c : C.Obj}
    (P : (F : Strict2Functor X C) × LaxCone X C c F) :
    Strict2Functor X ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩ :=
  let F := P.1
  let cone := P.2
  { mapObj := fun x => ⟨F.mapObj x, cone.leg x⟩
    mapHom := fun h => ⟨F.mapHom h, cone.cell h⟩
    map_id1 := fun x => by
      apply laxSliceHom_eq (F.map_id1 x)
      refine HEq.trans
        (castEq_heq rfl
          (Eq.trans (congrArg (C.str.comp1 (cone.leg x)) (F.map_id1 x))
            (C.str.comp1_id1 (cone.leg x)))
          (cone.cell (X.str.id1 x))).symm ?_
      refine HEq.trans (heq_of_eq (cone.cell_id1 x)) ?_
      exact (castEq_heq rfl (C.str.comp1_id1 (cone.leg x)).symm (C.str.id2 (cone.leg x))).symm
    map_comp1 := fun {x y z} k h => by
      apply laxSliceHom_eq (F.map_comp1 k h)
      refine HEq.trans
        (castEq_heq rfl (congrArg (C.str.comp1 (cone.leg z)) (F.map_comp1 k h))
          (cone.cell (X.str.comp1 k h))).symm ?_
      exact heq_of_eq (cone.cell_comp1 k h)
    mapTwo := fun θ => ⟨F.mapTwo θ, cone.cell_two θ⟩
    map_id2 := fun f => laxSliceTwoCell_eq_of_two (F.map_id2 f)
    map_vcomp := fun β α => laxSliceTwoCell_eq_of_two (F.map_vcomp β α)
    map_hcomp := fun β α => by
      apply laxSliceTwoCell_eq_of_two
      rw [laxSliceTwoCell_castEq_two]
      exact F.map_hcomp β α }

lemma coneToFunctor_functorToCone {X C : Strict2Cat.{u}} {c : C.Obj}
    (K : Strict2Functor X ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩) :
    coneToFunctor (functorToCone K) = K :=
  strict2Functor_eq (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

lemma sigma_laxCone_eq {X C : Strict2Cat.{u}} {c : C.Obj}
    {P Q : (F : Strict2Functor X C) × LaxCone X C c F}
    (hF : P.1 = Q.1)
    (hLeg : ∀ x, HEq (P.2.leg x) (Q.2.leg x))
    (hCell : ∀ {x y} (h : X.Hom x y), HEq (P.2.cell h) (Q.2.cell h)) :
    P = Q := by
  cases P with
  | mk F1 L1 =>
    cases Q with
    | mk F2 L2 =>
      dsimp at hF hLeg hCell
      subst hF
      cases L1 with
      | mk leg1 cell1 cid1 ccomp1 ctwo1 =>
        cases L2 with
        | mk leg2 cell2 cid2 ccomp2 ctwo2 =>
          dsimp at hLeg hCell
          have h1 : leg1 = leg2 := by
            funext x
            exact eq_of_heq (hLeg x)
          subst h1
          have h2 : @cell1 = @cell2 := by
            funext x y h
            exact eq_of_heq (hCell h)
          subst h2
          rfl

lemma functorToCone_coneToFunctor {X C : Strict2Cat.{u}} {c : C.Obj}
    (P : (F : Strict2Functor X C) × LaxCone X C c F) :
    functorToCone (coneToFunctor P) = P := by
  apply sigma_laxCone_eq
  · exact strict2Functor_eq (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  · intro x; exact HEq.rfl
  · intro x y h; exact HEq.rfl

end UniversalProperty

section LocallyDiscrete

lemma locallyDiscrete_laxSlice {C : Strict2Cat.{u}} {c : C.Obj}
    (hC : IsLocallyDiscrete C) :
    IsLocallyDiscrete ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, laxSliceStruct C c⟩ := by
  refine ⟨?_, ?_⟩
  · intro X Y u v θ
    have hmap : u.map = v.map := hC.1 θ.two
    apply laxSliceHom_eq hmap
    cases u with
    | mk umap ucell =>
      cases v with
      | mk vmap vcell =>
        dsimp at hmap
        cases hmap
        exact heq_of_eq (hC.2 ucell vcell)
  · intro X Y u v α β
    exact laxSliceTwoCell_eq_of_two (hC.2 α.two β.two)

def laxToStrict {C : Strict2Cat.{u}} {c : C.Obj} (hC : IsLocallyDiscrete C)
    {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : StrictSliceHom C c X Y where
  map := u.map
  comm := (hC.1 u.cell).symm

def strictToLax {C : Strict2Cat.{u}} {c : C.Obj}
    {X Y : LaxSliceObj C c} (s : StrictSliceHom C c X Y) : LaxSliceHom C c X Y where
  map := s.map
  cell := castEq rfl s.comm.symm (C.str.id2 X.arrow)

lemma strictToLax_laxToStrict {C : Strict2Cat.{u}} {c : C.Obj} (hC : IsLocallyDiscrete C)
    {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    strictToLax (laxToStrict hC u) = u := by
  refine laxSliceHom_eq rfl ?_
  dsimp [strictToLax, laxToStrict]
  refine HEq.trans (castEq_heq rfl (hC.1 u.cell).symm.symm (C.str.id2 X.arrow)) ?_
  have heq_two : ∀ {f g h : C.Hom X.dom c} (e : g = h)
      (α : C.TwoCell f g) (β : C.TwoCell f h), HEq α β := by
    intro f g h e α β
    cases e
    exact heq_of_eq (hC.2 α β)
  exact heq_two (hC.1 u.cell) (C.str.id2 X.arrow) u.cell

lemma laxToStrict_strictToLax {C : Strict2Cat.{u}} {c : C.Obj} (hC : IsLocallyDiscrete C)
    {X Y : LaxSliceObj C c} (s : StrictSliceHom C c X Y) :
    laxToStrict hC (strictToLax s) = s := by
  cases s
  rfl

end LocallyDiscrete

section SeparationExample

def sepComp1 : Option Bool → Option Bool → Option Bool
  | none, y => y
  | some v, _ => some v

def sepTwoCell (f g : Option Bool) : Type 0 :=
  PLift (f = g ∨ (f = some false ∧ g = some true))

lemma sepTwoCell_subsingleton {f g : Option Bool} (α β : sepTwoCell f g) : α = β := by
  cases α
  cases β
  rfl

def sep2Cat : Strict2Cat.{0} where
  Obj := PUnit
  Hom _ _ := Option Bool
  TwoCell := sepTwoCell
  str :=
    { id1 := fun _ => none
      comp1 := sepComp1
      id1_comp1 := fun _ => rfl
      comp1_id1 := fun f => by cases f <;> rfl
      comp1_assoc := fun h g f => by cases h <;> rfl
      id2 := fun _ => PLift.up (Or.inl rfl)
      vcomp := fun {a b f g h} β α => PLift.up (by
        rcases β with ⟨rfl | ⟨rfl, rfl⟩⟩
        · exact α.down
        · rcases α with ⟨rfl | ⟨rfl, hcontra⟩⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact False.elim (Bool.noConfusion (Option.some.inj hcontra)))
      id2_vcomp := fun α => sepTwoCell_subsingleton _ _
      vcomp_id2 := fun α => sepTwoCell_subsingleton _ _
      vcomp_assoc := fun γ β α => sepTwoCell_subsingleton _ _
      hcomp := fun {a b c g g' f f'} β α => PLift.up (by
        cases g with
        | none =>
          rcases β with ⟨rfl | ⟨hcontra, _⟩⟩
          · exact α.down
          · cases hcontra
        | some vg =>
          rcases β with ⟨rfl | ⟨h1, h2⟩⟩
          · exact Or.inl rfl
          · cases (Option.some.inj h1)
            subst h2
            exact Or.inr ⟨rfl, rfl⟩)
      hcomp_id2 := fun g f => sepTwoCell_subsingleton _ _
      interchange := fun β₂ β₁ α₂ α₁ => sepTwoCell_subsingleton _ _
      hcomp_id1_left := fun α => sepTwoCell_subsingleton _ _
      hcomp_id1_right := fun α => sepTwoCell_subsingleton _ _
      hcomp_assoc := fun γ β α => sepTwoCell_subsingleton _ _ }

lemma sep_witness :
    ∃ (C : Strict2Cat.{0}) (c : C.Obj) (X Y : LaxSliceObj C c),
      Nonempty (LaxSliceHom C c X Y) ∧
      (StrictSliceHom C c X Y → False) ∧
      (OplaxSliceHom C c X Y → False) ∧
      Nonempty (OplaxSliceHom C c Y X) ∧
      (LaxSliceHom C c Y X → False) := by
  refine ⟨sep2Cat, PUnit.unit, ⟨PUnit.unit, some false⟩, ⟨PUnit.unit, some true⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨none, PLift.up (Or.inr ⟨rfl, rfl⟩)⟩⟩
  · intro s
    have h := s.comm
    dsimp [sep2Cat, sepComp1] at h
    exact Bool.noConfusion (Option.some.inj h)
  · intro o
    rcases o.cell with ⟨h | ⟨h1, h2⟩⟩
    · dsimp [sep2Cat, sepComp1] at h
      exact Bool.noConfusion (Option.some.inj h)
    · dsimp [sep2Cat, sepComp1] at h1
      exact Bool.noConfusion (Option.some.inj h1)
  · exact ⟨⟨none, PLift.up (Or.inr ⟨rfl, rfl⟩)⟩⟩
  · intro l
    rcases l.cell with ⟨h | ⟨h1, h2⟩⟩
    · dsimp [sep2Cat, sepComp1] at h
      exact Bool.noConfusion (Option.some.inj h)
    · dsimp [sep2Cat, sepComp1] at h1
      exact Bool.noConfusion (Option.some.inj h1)

end SeparationExample

end OMA.P_mo_68728

theorem OMA.solution : type_of% @OMA.S_mo_68728.main := by
  refine ⟨?_, OMA.P_mo_68728.sep_witness⟩
  intro C c
  refine ⟨OMA.P_mo_68728.laxSliceStruct C c, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y Z v u; rfl
  · intro X Y u; rfl
  · intro X Y u v w β α; rfl
  · intro X Y Z v v' u u' β α; exact HEq.rfl
  · exact ⟨OMA.P_mo_68728.laxCommaStruct C c, ⟨OMA.P_mo_68728.laxSliceIsoComma C c⟩⟩
  · intro X
    exact ⟨OMA.P_mo_68728.functorToCone, OMA.P_mo_68728.coneToFunctor,
      OMA.P_mo_68728.coneToFunctor_functorToCone, OMA.P_mo_68728.functorToCone_coneToFunctor⟩
  · intro hC
    refine ⟨OMA.P_mo_68728.locallyDiscrete_laxSlice hC, ?_⟩
    intro X Y
    exact ⟨OMA.P_mo_68728.laxToStrict hC, OMA.P_mo_68728.strictToLax,
      OMA.P_mo_68728.strictToLax_laxToStrict hC, OMA.P_mo_68728.laxToStrict_strictToLax hC,
      fun _ => rfl⟩
