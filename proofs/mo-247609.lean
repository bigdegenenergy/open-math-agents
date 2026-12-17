import OMAStatements.S_mo_247609
import Mathlib.Tactic.Choose

open OMA.S_mo_247609

namespace OMA.P_mo_247609

theorem isIso_comp {C : SmallCat} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (C.comp f g) := (isoRel C).comp_mem hf hg

theorem map_isIso {C D : SmallCat} (F : Functor C D) {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso f) : IsIso (F.map f) := (isoRelMap F).map_W hf

noncomputable def inv' {C : SmallCat} {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso f) : C.Hom Y X :=
  Classical.choose h

theorem comp_inv' {C : SmallCat} {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso f) :
    C.comp f (inv' h) = C.id X := (Classical.choose_spec h).1

theorem inv'_comp {C : SmallCat} {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso f) :
    C.comp (inv' h) f = C.id Y := (Classical.choose_spec h).2

theorem inv_unique {C : SmallCat} {X Y : C.Obj} {f : C.Hom X Y} {g g' : C.Hom Y X}
    (h1 : C.comp f g = C.id X) (h2 : C.comp g' f = C.id Y) : g = g' := by
  calc g = C.comp (C.id Y) g := (C.id_comp g).symm
    _ = C.comp (C.comp g' f) g := by rw [h2]
    _ = C.comp g' (C.comp f g) := C.comp_assoc _ _ _
    _ = C.comp g' (C.id X) := by rw [h1]
    _ = g' := C.comp_id g'

def eqHom {C : SmallCat} {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  Eq.rec (motive := fun Z _ => C.Hom X Z) (C.id X) h

theorem eqHom_refl {C : SmallCat} {X : C.Obj} (h : X = X) : eqHom h = C.id X := rfl

theorem eqHom_comp_symm {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqHom h) (eqHom h.symm) = C.id X := by
  subst h; exact C.id_comp _

theorem eqHom_symm_comp {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqHom h.symm) (eqHom h) = C.id Y := by
  subst h; exact C.id_comp _

theorem functor_ext {C D : SmallCat} {F G : Functor C D} (ho : ∀ X, F.obj X = G.obj X)
    (hm : ∀ {X Y : C.Obj} (m : C.Hom X Y),
      F.map m = D.comp (eqHom (ho X)) (D.comp (G.map m) (eqHom (ho Y).symm))) : F = G := by
  cases F with
  | mk fo fm fi fc =>
  cases G with
  | mk go gm gi gc =>
  have h1 : fo = go := funext ho
  subst h1
  have h2 : @fm = @gm := by
    funext X Y m
    have h3 := hm m
    rw [show eqHom (ho X) = D.id (fo X) from rfl, show eqHom (ho Y).symm = D.id (fo Y) from rfl,
      D.id_comp, D.comp_id] at h3
    exact h3
  subst h2
  rfl

theorem functor_ext_rfl {C D : SmallCat} {F G : Functor C D} (ho : F.obj = G.obj)
    (hm : ∀ {X Y : C.Obj} (m : C.Hom X Y), HEq (F.map m) (G.map m)) : F = G := by
  cases F with
  | mk fo fm fi fc =>
  cases G with
  | mk go gm gi gc =>
  have ho' : fo = go := ho
  subst ho'
  have h2 : @fm = @gm := by
    funext X Y m
    exact eq_of_heq (hm m)
  subst h2
  rfl

theorem relFunctor_ext {A B : RelCat} {F G : RelFunctor A B} (h : F.toFunctor = G.toFunctor) :
    F = G := by
  cases F; cases G; cases h; rfl

theorem map_iff {C D : SmallCat} {F G : Functor C D} (h : F = G)
    (P : ∀ x y : D.Obj, D.Hom x y → Prop) {x y : C.Obj} (m : C.Hom x y) :
    P _ _ (F.map m) ↔ P _ _ (G.map m) := by
  subst h; exact Iff.rfl

noncomputable def interp {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    {X Y : R.cat.Obj} → ZigZag R X Y → C.Hom (f.toFunctor.obj X) (f.toFunctor.obj Y)
  | _, _, .nil _ => C.id _
  | _, _, .fwd g p => C.comp (f.toFunctor.map g) (interp f p)
  | _, _, .bwd _ hw p => C.comp (inv' (f.map_W hw)) (interp f p)

theorem interp_step {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) {X Y : R.cat.Obj}
    {p q : ZigZag R X Y} (h : LocStep R p q) : interp f p = interp f q := by
  induction h with
  | id_fwd p =>
    show C.comp (f.toFunctor.map (R.cat.id _)) (interp f p) = interp f p
    rw [f.toFunctor.map_id]; exact C.id_comp _
  | comp_fwd g1 g2 p =>
    show C.comp (f.toFunctor.map (R.cat.comp g1 g2)) (interp f p) =
      C.comp (f.toFunctor.map g1) (C.comp (f.toFunctor.map g2) (interp f p))
    rw [f.toFunctor.map_comp]; exact C.comp_assoc _ _ _
  | fwd_bwd w hw p =>
    show C.comp (f.toFunctor.map w) (C.comp (inv' (f.map_W hw)) (interp f p)) = interp f p
    exact (C.comp_assoc _ _ _).symm.trans
      ((congrArg (fun t => C.comp t (interp f p)) (comp_inv' (f.map_W hw))).trans (C.id_comp _))
  | bwd_fwd w hw p =>
    show C.comp (inv' (f.map_W hw)) (C.comp (f.toFunctor.map w) (interp f p)) = interp f p
    exact (C.comp_assoc _ _ _).symm.trans
      ((congrArg (fun t => C.comp t (interp f p)) (inv'_comp (f.map_W hw))).trans (C.id_comp _))
  | fwd_congr g _ ih =>
    exact congrArg (C.comp (f.toFunctor.map g)) ih
  | bwd_congr w hw _ ih =>
    exact congrArg (C.comp (inv' (f.map_W hw))) ih

theorem interp_append {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) {X Y : R.cat.Obj}
    (p : ZigZag R X Y) : ∀ {Z : R.cat.Obj} (q : ZigZag R Y Z),
    interp f (p.append q) = C.comp (interp f p) (interp f q) := by
  induction p with
  | nil _ => intro _ q; exact (C.id_comp _).symm
  | fwd g p ih =>
    intro _ q
    show C.comp (f.toFunctor.map g) (interp f (p.append q)) =
      C.comp (C.comp (f.toFunctor.map g) (interp f p)) (interp f q)
    rw [ih]; exact (C.comp_assoc _ _ _).symm
  | bwd w hw p ih =>
    intro _ q
    show C.comp (inv' (f.map_W hw)) (interp f (p.append q)) =
      C.comp (C.comp (inv' (f.map_W hw)) (interp f p)) (interp f q)
    rw [ih]; exact (C.comp_assoc _ _ _).symm

noncomputable def lift {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    Functor (hoCat R) C where
  obj := f.toFunctor.obj
  map {X Y} := Quot.lift (fun p => interp f p) (fun _ _ h => interp_step f h)
  map_id _ := rfl
  map_comp {X Y Z} a b := by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q => exact interp_append f p q

theorem lift_fac {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    RelFunctor.comp (unitRel R) (isoRelMap (lift f)) = f := by
  apply relFunctor_ext
  refine functor_ext_rfl rfl ?_
  intro X Y m
  exact heq_of_eq (C.comp_id _)

theorem lift_unique {R : RelCat} {C : SmallCat} (g : Functor (hoCat R) C) :
    g = lift (RelFunctor.comp (unitRel R) (isoRelMap g)) := by
  refine functor_ext_rfl rfl ?_
  intro X Y m
  apply heq_of_eq
  induction m using Quot.ind with
  | _ p =>
    induction p with
    | nil X => exact g.map_id X
    | fwd h p ih =>
      exact (g.map_comp (Quot.mk (LocStep R) (ZigZag.fwd h (ZigZag.nil _)))
        (Quot.mk (LocStep R) p)).trans (congrArg (C.comp _) ih)
    | bwd w hw p ih =>
      have hI : IsIso (g.map (Quot.mk (LocStep R) (ZigZag.fwd w (ZigZag.nil _)))) :=
        (RelFunctor.comp (unitRel R) (isoRelMap g)).map_W hw
      have key : g.map (Quot.mk (LocStep R) (ZigZag.bwd w hw (ZigZag.nil _))) = inv' hI := by
        refine (inv_unique (comp_inv' hI) ?_).symm
        exact ((g.map_comp (Quot.mk (LocStep R) (ZigZag.bwd w hw (ZigZag.nil _)))
          (Quot.mk (LocStep R) (ZigZag.fwd w (ZigZag.nil _)))).symm.trans
          (congrArg g.map (Quot.sound (LocStep.bwd_fwd w hw (ZigZag.nil _))))).trans (g.map_id _)
      exact ((g.map_comp (Quot.mk (LocStep R) (ZigZag.bwd w hw (ZigZag.nil _)))
        (Quot.mk (LocStep R) p)).trans
        (congrArg (fun t => C.comp t (g.map (Quot.mk (LocStep R) p))) key)).trans
        (congrArg (C.comp (inv' hI)) ih)

def idIso (C : SmallCat) : RelFunctor (isoRel C) (isoRel C) := ⟨Functor.id C, fun h => h⟩

noncomputable def Ef (C : SmallCat) : Functor (hoCat (isoRel C)) C := lift (idIso C)

def Lf (C : SmallCat) : Functor C (hoCat (isoRel C)) := locFunctor (isoRel C)

theorem LE (C : SmallCat) : Functor.comp (Lf C) (Ef C) = Functor.id C :=
  functor_ext_rfl rfl (fun m => heq_of_eq (C.comp_id m))

theorem EL (C : SmallCat) : Functor.comp (Ef C) (Lf C) = Functor.id (hoCat (isoRel C)) := by
  refine functor_ext_rfl rfl ?_
  intro X Y m
  apply heq_of_eq
  induction m using Quot.ind with
  | _ p =>
    induction p with
    | nil X => exact (locFunctor (isoRel C)).map_id X
    | fwd h p ih =>
      exact ((locFunctor (isoRel C)).map_comp h ((Ef C).map (Quot.mk _ p))).trans
        (congrArg ((hoCat (isoRel C)).comp ((locFunctor (isoRel C)).map h)) ih)
    | bwd w hw p ih =>
      have key : (locFunctor (isoRel C)).map (inv' hw) =
          Quot.mk (LocStep (isoRel C)) (ZigZag.bwd w hw (ZigZag.nil _)) := by
        refine inv_unique (f := (locFunctor (isoRel C)).map w) ?_ ?_
        · exact (((locFunctor (isoRel C)).map_comp w (inv' hw)).symm.trans
            (congrArg (locFunctor (isoRel C)).map (comp_inv' hw))).trans
            ((locFunctor (isoRel C)).map_id _)
        · exact Quot.sound (LocStep.bwd_fwd w hw (ZigZag.nil _))
      exact (((locFunctor (isoRel C)).map_comp (inv' hw) ((Ef C).map (Quot.mk _ p))).trans
        (congrArg (fun t => (hoCat (isoRel C)).comp t
          ((locFunctor (isoRel C)).map ((Ef C).map (Quot.mk _ p)))) key)).trans
        (congrArg ((hoCat (isoRel C)).comp
          (Quot.mk (LocStep (isoRel C)) (ZigZag.bwd w hw (ZigZag.nil _)))) ih)

theorem hoE {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    Functor.comp (hoMap f) (Ef C) = lift f := by
  refine (lift_unique _).trans (congrArg lift ?_)
  apply relFunctor_ext
  refine functor_ext_rfl rfl ?_
  intro X Y m
  exact heq_of_eq (C.comp_id _)

def natRefl {C D : SmallCat} (F : Functor C D) : NatIso F F where
  hom X := D.id _
  inv X := D.id _
  hom_inv_id X := D.id_comp _
  inv_hom_id X := D.id_comp _
  naturality f := by rw [D.comp_id, D.id_comp]

theorem isEquiv_id (C : SmallCat) : IsEquiv (Functor.id C) :=
  ⟨Functor.id C, ⟨natRefl (Functor.id C)⟩, ⟨natRefl (Functor.id C)⟩⟩

def whisker {C D E E' : SmallCat} (N : Functor C D) {H K : Functor D E} (β : NatIso H K)
    (M : Functor E E') :
    NatIso (Functor.comp N (Functor.comp H M)) (Functor.comp N (Functor.comp K M)) where
  hom X := M.map (β.hom (N.obj X))
  inv X := M.map (β.inv (N.obj X))
  hom_inv_id X :=
    ((M.map_comp _ _).symm.trans (congrArg M.map (β.hom_inv_id (N.obj X)))).trans (M.map_id _)
  inv_hom_id X :=
    ((M.map_comp _ _).symm.trans (congrArg M.map (β.inv_hom_id (N.obj X)))).trans (M.map_id _)
  naturality f :=
    ((M.map_comp _ _).symm.trans (congrArg M.map (β.naturality (N.map f)))).trans (M.map_comp _ _)

theorem comp_id_left {C D : SmallCat} (G : Functor C D) : Functor.comp (Functor.id C) G = G := rfl

theorem comp_id_right {C D : SmallCat} (G : Functor C D) : Functor.comp G (Functor.id D) = G := rfl

theorem comp_assoc' {C D E E' : SmallCat} (F : Functor C D) (G : Functor D E) (H : Functor E E') :
    Functor.comp (Functor.comp F G) H = Functor.comp F (Functor.comp G H) := rfl

theorem isEquiv_comp_iso {C D D' : SmallCat} {F : Functor C D} {M : Functor D D'}
    {N : Functor D' D} (hMN : Functor.comp M N = Functor.id D)
    (hNM : Functor.comp N M = Functor.id D') (hF : IsEquiv F) : IsEquiv (Functor.comp F M) := by
  obtain ⟨G, ⟨α⟩, ⟨β⟩⟩ := hF
  refine ⟨Functor.comp N G, ⟨?_⟩, ⟨?_⟩⟩
  · have e : Functor.comp (Functor.comp F M) (Functor.comp N G) = Functor.comp F G := by
      rw [comp_assoc', ← comp_assoc' M N G, hMN, comp_id_left]
    rw [e]; exact α
  · have w := whisker N β M
    have e2 : Functor.comp N (Functor.comp (Functor.id D) M) = Functor.id D' := hNM
    rw [e2] at w
    exact w

theorem iff_part {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    IsWeakEquiv f ↔ IsEquiv (lift f) := by
  show IsEquiv (hoMap f) ↔ _
  constructor
  · intro h
    rw [← hoE f]
    exact isEquiv_comp_iso (EL C) (LE C) h
  · intro h
    have h2 := isEquiv_comp_iso (F := lift f) (LE C) (EL C) h
    rw [← hoE f, comp_assoc', EL C, comp_id_right] at h2
    exact h2

theorem lift_unit (R : RelCat) : lift (unitRel R) = Functor.id (hoCat R) :=
  (lift_unique (Functor.id (hoCat R))).symm

theorem unit_we (R : RelCat) : IsWeakEquiv (unitRel R) := by
  have h := iff_part (unitRel R)
  rw [lift_unit] at h
  exact h.2 (isEquiv_id _)

def zconj {P Q : SmallCat} {J : Functor P Q} {G : Functor Q P}
    (h : ∀ a, P.Hom a (G.obj (J.obj a))) (i : ∀ a, P.Hom (G.obj (J.obj a)) a)
    {a a' : P.Obj} (k : Q.Hom (J.obj a) (J.obj a')) : P.Hom a a' :=
  P.comp (h a) (P.comp (G.map k) (i a'))

theorem zconj_id {P Q : SmallCat} {J : Functor P Q} {G : Functor Q P}
    (h : ∀ a, P.Hom a (G.obj (J.obj a))) (i : ∀ a, P.Hom (G.obj (J.obj a)) a)
    (hi1 : ∀ a, P.comp (h a) (i a) = P.id a) (a : P.Obj) :
    zconj h i (Q.id (J.obj a)) = P.id a := by
  unfold zconj; rw [G.map_id, P.id_comp]; exact hi1 a

theorem zconj_comp {P Q : SmallCat} {J : Functor P Q} {G : Functor Q P}
    (h : ∀ a, P.Hom a (G.obj (J.obj a))) (i : ∀ a, P.Hom (G.obj (J.obj a)) a)
    (hi2 : ∀ a, P.comp (i a) (h a) = P.id (G.obj (J.obj a)))
    {a b c : P.Obj} (k : Q.Hom (J.obj a) (J.obj b)) (k' : Q.Hom (J.obj b) (J.obj c)) :
    zconj h i (Q.comp k k') = P.comp (zconj h i k) (zconj h i k') := by
  unfold zconj
  rw [G.map_comp]
  simp only [P.comp_assoc]
  rw [← P.comp_assoc (i b) (h b), hi2, P.id_comp]

theorem zconj_J {P Q : SmallCat} {J : Functor P Q} {G : Functor Q P}
    (h : ∀ a, P.Hom a (G.obj (J.obj a))) (i : ∀ a, P.Hom (G.obj (J.obj a)) a)
    (hi1 : ∀ a, P.comp (h a) (i a) = P.id a)
    (hnat : ∀ {a a' : P.Obj} (v : P.Hom a a'), P.comp v (h a') = P.comp (h a) (G.map (J.map v)))
    {a a' : P.Obj} (v : P.Hom a a') : zconj h i (J.map v) = v := by
  unfold zconj
  rw [← P.comp_assoc, ← hnat, P.comp_assoc, hi1, P.comp_id]

theorem zconj_iso {P Q : SmallCat} {J : Functor P Q} {G : Functor Q P}
    (h : ∀ a, P.Hom a (G.obj (J.obj a))) (i : ∀ a, P.Hom (G.obj (J.obj a)) a)
    (hi1 : ∀ a, P.comp (h a) (i a) = P.id a)
    (hi2 : ∀ a, P.comp (i a) (h a) = P.id (G.obj (J.obj a)))
    {a a' : P.Obj} {k : Q.Hom (J.obj a) (J.obj a')} (hk : IsIso k) : IsIso (zconj h i k) := by
  obtain ⟨k', e1, e2⟩ := hk
  exact ⟨zconj h i k', by rw [← zconj_comp h i hi2, e1, zconj_id h i hi1],
    by rw [← zconj_comp h i hi2, e2, zconj_id h i hi1]⟩

def zpsi {P Q D : SmallCat} {J : Functor P Q} {G : Functor Q P}
    (h : ∀ a, P.Hom a (G.obj (J.obj a))) (i : ∀ a, P.Hom (G.obj (J.obj a)) a)
    (hi1 : ∀ a, P.comp (h a) (i a) = P.id a)
    (hi2 : ∀ a, P.comp (i a) (h a) = P.id (G.obj (J.obj a)))
    (K : Functor D Q) (σ : D.Obj → P.Obj) (ρ : ∀ b, Q.Hom (J.obj (σ b)) (K.obj b))
    (ρ' : ∀ b, Q.Hom (K.obj b) (J.obj (σ b)))
    (h1 : ∀ b, Q.comp (ρ b) (ρ' b) = Q.id (J.obj (σ b)))
    (h2 : ∀ b, Q.comp (ρ' b) (ρ b) = Q.id (K.obj b)) : Functor D P where
  obj := σ
  map u := zconj h i (Q.comp (ρ _) (Q.comp (K.map u) (ρ' _)))
  map_id b := by
    show zconj h i (Q.comp (ρ b) (Q.comp (K.map (D.id b)) (ρ' b))) = P.id (σ b)
    rw [K.map_id, Q.id_comp, h1, zconj_id h i hi1]
  map_comp {b b' b''} u u' := by
    show zconj h i (Q.comp (ρ b) (Q.comp (K.map (D.comp u u')) (ρ' b''))) =
      P.comp (zconj h i (Q.comp (ρ b) (Q.comp (K.map u) (ρ' b'))))
        (zconj h i (Q.comp (ρ b') (Q.comp (K.map u') (ρ' b''))))
    rw [← zconj_comp h i hi2, K.map_comp]
    congr 1
    simp only [Q.comp_assoc]
    rw [← Q.comp_assoc (ρ' b') (ρ b'), h2, Q.id_comp]

theorem zkey {A B : RelCat} {C : SmallCat} (f : RelFunctor A (isoRel C)) (j : RelFunctor A B)
    {G : Functor (hoCat B) (hoCat A)}
    (h : ∀ a, (hoCat A).Hom a (G.obj ((hoMap j).obj a)))
    (i : ∀ a, (hoCat A).Hom (G.obj ((hoMap j).obj a)) a)
    (hi1 : ∀ a, (hoCat A).comp (h a) (i a) = (hoCat A).id a)
    (hnat : ∀ {a a' : (hoCat A).Obj} (v : (hoCat A).Hom a a'),
      (hoCat A).comp v (h a') = (hoCat A).comp (h a) (G.map ((hoMap j).map v)))
    {a a' s s' : A.cat.Obj} (v : A.cat.Hom a a') (e : s = a) (e' : s' = a')
    (r : (hoCat B).Hom (j.toFunctor.obj s) (j.toFunctor.obj a))
    (r' : (hoCat B).Hom (j.toFunctor.obj a') (j.toFunctor.obj s'))
    (hr : r = eqHom (C := hoCat B) (congrArg j.toFunctor.obj e))
    (hr' : r' = eqHom (C := hoCat B) (congrArg j.toFunctor.obj e').symm) :
    (lift f).map (zconj h i ((hoCat B).comp r
        ((hoCat B).comp ((locFunctor B).map (j.toFunctor.map v)) r'))) =
      C.comp (eqHom (C := C) (congrArg f.toFunctor.obj e))
        (C.comp (f.toFunctor.map v) (eqHom (C := C) (congrArg f.toFunctor.obj e').symm)) := by
  subst e
  subst e'
  subst hr
  subst hr'
  have e1 : (hoCat B).comp ((hoCat B).id _) ((hoCat B).comp ((hoMap j).map ((locFunctor A).map v))
      ((hoCat B).id _)) = (hoMap j).map ((locFunctor A).map v) :=
    ((hoCat B).id_comp _).trans ((hoCat B).comp_id _)
  have e2 := zconj_J h i hi1 hnat ((locFunctor A).map v)
  exact (congrArg (fun t => (lift f).map (zconj h i t)) e1).trans
    ((congrArg (lift f).map e2).trans (C.id_comp _).symm)

def toIso {A X : RelCat} (hW : ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f)
    (f : RelFunctor A X) : RelFunctor A (isoRel X.cat) :=
  ⟨f.toFunctor, fun hw => (hW _).1 (f.map_W hw)⟩

def idRel (X : RelCat) : RelFunctor X X := ⟨Functor.id X.cat, fun h => h⟩

theorem fib_of_W {X : RelCat} (hW : ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f) :
    IsFibrant X := by
  intro A B j hj f
  obtain ⟨hinj, G, ⟨η⟩, ⟨ε⟩⟩ := hj
  obtain ⟨ηh, ηi, ηhi, ηih, ηnat⟩ : ∃ (ηh : ∀ a, (hoCat A).Hom a (G.obj ((hoMap j).obj a)))
      (ηi : ∀ a, (hoCat A).Hom (G.obj ((hoMap j).obj a)) a),
      (∀ a, (hoCat A).comp (ηh a) (ηi a) = (hoCat A).id a) ∧
      (∀ a, (hoCat A).comp (ηi a) (ηh a) = (hoCat A).id (G.obj ((hoMap j).obj a))) ∧
      (∀ {a a' : (hoCat A).Obj} (v : (hoCat A).Hom a a'),
        (hoCat A).comp v (ηh a') = (hoCat A).comp (ηh a) (G.map ((hoMap j).map v))) :=
    ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id, η.naturality⟩
  obtain ⟨εh, εi, εhi, εih⟩ : ∃ (εh : ∀ b, (hoCat B).Hom (j.toFunctor.obj (G.obj b)) b)
      (εi : ∀ b, (hoCat B).Hom b (j.toFunctor.obj (G.obj b))),
      (∀ b, (hoCat B).comp (εh b) (εi b) = (hoCat B).id (j.toFunctor.obj (G.obj b))) ∧
      (∀ b, (hoCat B).comp (εi b) (εh b) = (hoCat B).id b) :=
    ⟨ε.hom, ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩
  have hσex : ∀ b : B.cat.Obj, ∃ a : A.cat.Obj, (∀ a', j.toFunctor.obj a' = b → a = a') ∧
      ((¬ ∃ a', j.toFunctor.obj a' = b) → a = G.obj b) := by
    intro b
    by_cases hb : ∃ a', j.toFunctor.obj a' = b
    · obtain ⟨a', rfl⟩ := hb
      exact ⟨a', fun a'' h => (hinj h).symm, fun hn => absurd ⟨a', rfl⟩ hn⟩
    · exact ⟨G.obj b, fun a' h => absurd ⟨a', h⟩ hb, fun _ => rfl⟩
  choose σ hσ0 using hσex
  have hσ : ∀ a, σ (j.toFunctor.obj a) = a := fun a => (hσ0 _).1 a rfl
  have hσ' : ∀ b, (¬ ∃ a, j.toFunctor.obj a = b) → σ b = G.obj b := fun b hb => (hσ0 b).2 hb
  have hρex : ∀ b, ∃ r : (hoCat B).Hom (j.toFunctor.obj (σ b)) b,
      ∃ r' : (hoCat B).Hom b (j.toFunctor.obj (σ b)),
      (hoCat B).comp r r' = (hoCat B).id (j.toFunctor.obj (σ b)) ∧
      (hoCat B).comp r' r = (hoCat B).id b ∧
      ∀ h : j.toFunctor.obj (σ b) = b,
        r = eqHom (C := hoCat B) h ∧ r' = eqHom (C := hoCat B) h.symm := by
    intro b
    by_cases hb : ∃ a, j.toFunctor.obj a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨eqHom (C := hoCat B) (congrArg j.toFunctor.obj (hσ a)),
        eqHom (C := hoCat B) (congrArg j.toFunctor.obj (hσ a)).symm,
        eqHom_comp_symm (C := hoCat B) _, eqHom_symm_comp (C := hoCat B) _, fun _ => ⟨rfl, rfl⟩⟩
    · have e : j.toFunctor.obj (σ b) = j.toFunctor.obj (G.obj b) := congrArg _ (hσ' b hb)
      refine ⟨(hoCat B).comp (eqHom (C := hoCat B) e) (εh b),
        (hoCat B).comp (εi b) (eqHom (C := hoCat B) e.symm), ?_, ?_,
        fun h => absurd ⟨_, h⟩ hb⟩
      · exact (((hoCat B).comp_assoc (eqHom (C := hoCat B) e) (εh b)
          ((hoCat B).comp (εi b) (eqHom (C := hoCat B) e.symm))).trans
          (congrArg ((hoCat B).comp (eqHom (C := hoCat B) e))
          ((((hoCat B).comp_assoc (εh b) (εi b) (eqHom (C := hoCat B) e.symm)).symm.trans
          (congrArg (fun t => (hoCat B).comp t (eqHom (C := hoCat B) e.symm)) (εhi b))).trans
          ((hoCat B).id_comp _)))).trans (eqHom_comp_symm (C := hoCat B) e)
      · exact (((hoCat B).comp_assoc (εi b) (eqHom (C := hoCat B) e.symm)
          ((hoCat B).comp (eqHom (C := hoCat B) e) (εh b))).trans
          (congrArg ((hoCat B).comp (εi b))
          ((((hoCat B).comp_assoc (eqHom (C := hoCat B) e.symm) (eqHom (C := hoCat B) e) (εh b)).symm.trans
          (congrArg (fun t => (hoCat B).comp t (εh b)) (eqHom_symm_comp (C := hoCat B) e))).trans
          ((hoCat B).id_comp _)))).trans (εih b)
  choose ρ ρ' hρ1 hρ2 hρ3 using hρex
  refine ⟨⟨Functor.comp (zpsi ηh ηi ηhi ηih (locFunctor B) σ ρ ρ' hρ1 hρ2) (lift (toIso hW f)),
    ?_⟩, ?_⟩
  · intro b b' u hu
    have hr : IsIso (ρ b) := ⟨ρ' b, hρ1 b, hρ2 b⟩
    have hr' : IsIso (ρ' b') := ⟨ρ b', hρ2 b', hρ1 b'⟩
    have hk := isIso_comp hr (isIso_comp ((unitRel B).map_W hu) hr')
    exact (hW _).2 (map_isIso (lift (toIso hW f)) (zconj_iso ηh ηi ηhi ηih hk))
  · apply relFunctor_ext
    refine functor_ext (fun a => congrArg f.toFunctor.obj (hσ a)) ?_
    intro a a' v
    exact zkey (toIso hW f) j ηh ηi ηhi ηnat v (hσ a) (hσ a') (ρ _) (ρ' _)
      (hρ3 _ (congrArg j.toFunctor.obj (hσ a))).1 (hρ3 _ (congrArg j.toFunctor.obj (hσ a'))).2

theorem fib_iff (X : RelCat) :
    IsFibrant X ↔ (∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f) := by
  constructor
  · intro hX x y m
    obtain ⟨l, hl⟩ := hX (unitRel X)
      (show IsAcyclicCofib (unitRel X) from And.intro (fun a b h => h) (unit_we X)) (idRel X)
    have hl' : Functor.comp (locFunctor X) l.toFunctor = Functor.id X.cat :=
      congrArg RelFunctor.toFunctor hl
    constructor
    · intro hm
      exact (map_iff hl' (fun _ _ t => IsIso t) m).1 (map_isIso l.toFunctor ((unitRel X).map_W hm))
    · intro hm
      exact (map_iff hl' (fun _ _ t => X.W t) m).1 (l.map_W (map_isIso (locFunctor X) hm))
  · intro hW
    exact fib_of_W hW

theorem sat_of_fib (X : RelCat) (hX : IsFibrant X) : IsSaturated X := by
  have hW : ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f := (fib_iff X).1 hX
  intro x y m hm
  have h1 := map_isIso (lift (toIso hW (idRel X))) hm
  have h2 : (lift (toIso hW (idRel X))).map ((locFunctor X).map m) = m := X.cat.comp_id m
  rw [h2] at h1
  exact (hW m).2 h1

def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (b = false → a = false)
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => PLift.down f (PLift.down g h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def arrowRel : RelCat where
  cat := arrowCat
  W _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

theorem part5 : ∃ X : RelCat, IsSaturated X ∧ ¬ IsFibrant X := by
  refine ⟨arrowRel, fun _ _ => trivial, fun hX => ?_⟩
  have hW : ∀ {x y : arrowRel.cat.Obj} (f : arrowRel.cat.Hom x y), arrowRel.W f ↔ IsIso f :=
    (fib_iff arrowRel).1 hX
  obtain ⟨g, _, _⟩ :=
    (hW (x := false) (y := true) (⟨fun _ => rfl⟩ : arrowCat.Hom false true)).1 trivial
  exact Bool.noConfusion (PLift.down g rfl)

end OMA.P_mo_247609

open OMA.P_mo_247609

theorem OMA.solution : type_of% @OMA.S_mo_247609.main := by
  refine ⟨fun R C f => ⟨OMA.P_mo_247609.lift f, OMA.P_mo_247609.lift_fac f,
    fun g' hg' => (OMA.P_mo_247609.lift_unique g').trans (congrArg OMA.P_mo_247609.lift hg'),
    OMA.P_mo_247609.iff_part f⟩, OMA.P_mo_247609.unit_we, fun X => OMA.P_mo_247609.fib_iff X,
    OMA.P_mo_247609.sat_of_fib, OMA.P_mo_247609.part5⟩
