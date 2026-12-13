import OMAStatements.S_mo_483387
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_483387

namespace OMA.P_mo_483387

def sub {S : PointedShiftCat} (U : FullShiftSubcat S) : PointedShiftCat where
  Obj := Subtype U.P
  Hom X Y := S.Hom X.val Y.val
  id X := S.id X.val
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  comp_assoc := S.comp_assoc
  zero := ⟨S.zero, U.zero_mem⟩
  toZero X := S.toZero X.val
  fromZero X := S.fromZero X.val
  toZero_unique := S.toZero_unique
  fromZero_unique := S.fromZero_unique
  suspObj X := ⟨S.suspObj X.val, U.susp_mem X.property⟩
  suspMap := S.suspMap
  susp_id X := S.susp_id X.val
  susp_comp := S.susp_comp
  loopObj X := ⟨S.loopObj X.val, U.loop_mem X.property⟩
  loopMap := S.loopMap
  loop_id X := S.loop_id X.val
  loop_comp := S.loop_comp
  unit X := S.unit X.val
  unitInv X := S.unitInv X.val
  unit_inv X := S.unit_inv X.val
  inv_unit X := S.inv_unit X.val
  unit_nat := S.unit_nat
  counit X := S.counit X.val
  counitInv X := S.counitInv X.val
  counit_inv X := S.counit_inv X.val
  inv_counit X := S.inv_counit X.val
  counit_nat := S.counit_nat

def underlying (E : SpecEnrichedCat) : PointedShiftCat where
  Obj := E.Obj
  Hom X Y := E.Map X Y 0
  id := E.id
  comp := E.comp
  id_comp f := E.id_comp (m := 0) f
  comp_id := E.comp_id
  comp_assoc h g f := E.comp_assoc (m := 0) (n := 0) (k := 0) h g f
  zero := E.zero
  toZero X := E.pt X E.zero 0
  fromZero X := E.pt E.zero X 0
  toZero_unique := E.toZero_unique
  fromZero_unique := E.fromZero_unique
  suspObj := E.suspObj
  suspMap := E.suspMap
  susp_id := E.susp_id
  susp_comp := E.susp_comp
  loopObj := E.loopObj
  loopMap := E.loopMap
  loop_id := E.loop_id
  loop_comp := E.loop_comp
  unit := E.unit
  unitInv := E.unitInv
  unit_inv := E.unit_inv
  inv_unit := E.inv_unit
  unit_nat := E.unit_nat
  counit := E.counit
  counitInv := E.counitInv
  counit_inv := E.counit_inv
  inv_counit := E.inv_counit
  counit_nat := E.counit_nat

variable (C : PointedShiftCat)

lemma iterComm (F : C.Obj → C.Obj) (h : ∀ X, F (C.suspObj X) = C.suspObj (F X))
    (n : Nat) (X : C.Obj) : F (iterSusp C n X) = iterSusp C n (F X) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans (congrArg C.suspObj ih)

lemma iterSum (n m : Nat) (X : C.Obj) :
    iterSusp C m (iterSusp C n X) = iterSusp C (n + m) X := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg C.suspObj ih

def imap (n : Nat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.Hom (iterSusp C n X) (iterSusp C n Y) :=
  match n with
  | 0 => f
  | n + 1 => C.suspMap (imap n f)

@[simp] lemma imapId (n : Nat) (X : C.Obj) : imap C n (C.id X) = C.id _ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg C.suspMap ih).trans (C.susp_id _)

@[simp] lemma imapComp (n : Nat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    imap C n (C.comp g f) = C.comp (imap C n g) (imap C n f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg C.suspMap ih).trans (C.susp_comp ..)

def tr {X Y X' Y' : C.Obj} (p : X = X') (q : Y = Y') (f : C.Hom X Y) :
    C.Hom X' Y' := p ▸ q ▸ f

@[simp] lemma trRefl {X Y : C.Obj} (f : C.Hom X Y) : tr C rfl rfl f = f := rfl

@[simp] lemma trTr {X Y X' Y' X'' Y'' : C.Obj} (p : X = X') (q : Y = Y')
    (p' : X' = X'') (q' : Y' = Y'') (f : C.Hom X Y) :
    tr C p' q' (tr C p q f) = tr C (p.trans p') (q.trans q') f := by
  cases p; cases q; cases p'; cases q'; rfl

@[simp] lemma compTr {X Y Z X' Y' Z' : C.Obj} (p : X = X') (q : Y = Y')
    (r : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (tr C q r g) (tr C p q f) = tr C p r (C.comp g f) := by
  cases p; cases q; cases r; rfl

@[simp] lemma compTrLeft {X Y Z Z' : C.Obj} (r : Z = Z')
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (tr C rfl r g) f = tr C rfl r (C.comp g f) := by
  cases r; rfl

lemma compTrMid {X Y Z Y' Z' : C.Obj} (q : Y = Y') (r : Z = Z')
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (tr C q r g) (tr C rfl q f) = tr C rfl r (C.comp g f) :=
  compTr C rfl q r g f

@[simp] lemma imapTr (n : Nat) {X Y X' Y' : C.Obj} (p : X = X') (q : Y = Y')
    (f : C.Hom X Y) : imap C n (tr C p q f) =
      tr C (congrArg (iterSusp C n) p) (congrArg (iterSusp C n) q) (imap C n f) := by
  cases p; cases q; rfl

@[simp] lemma suspTr {X Y X' Y' : C.Obj} (p : X = X') (q : Y = Y') (f : C.Hom X Y) :
    C.suspMap (tr C p q f) =
      tr C (congrArg C.suspObj p) (congrArg C.suspObj q) (C.suspMap f) := by
  cases p; cases q; rfl

lemma imapSum (n m : Nat) {X Y : C.Obj} (f : C.Hom X Y) :
    imap C (n + m) f =
      tr C (iterSum C n m X) (iterSum C n m Y) (imap C m (imap C n f)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change C.suspMap (imap C (n + m) f) = _
    rw [ih, suspTr]
    rfl

lemma imapComm (n : Nat) {X Y : C.Obj} (f : C.Hom X Y) :
    imap C n (C.suspMap f) =
      tr C (iterComm C C.suspObj (fun _ => rfl) n X)
        (iterComm C C.suspObj (fun _ => rfl) n Y) (C.suspMap (imap C n f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change C.suspMap (imap C n (C.suspMap f)) = _
    rw [ih, suspTr]
    rfl

abbrev G (X Y : C.Obj) (n : Nat) := C.Hom X (iterSusp C n Y)

lemma gradeCast {X Y : C.Obj} {n m : Nat} (p : n = m) (f : G C X Y n) :
    cast (congrArg (G C X Y) p) f = tr C rfl (congrArg (fun k => iterSusp C k Y) p) f := by
  cases p; rfl

def gc {X Y Z : C.Obj} {m n : Nat} (g : G C Y Z n) (f : G C X Y m) :
    G C X Z (n + m) :=
  tr C rfl (iterSum C n m Z) (C.comp (imap C m g) f)

lemma gcAssoc {W X Y Z : C.Obj} {m n k : Nat} (h : G C Y Z k) (g : G C X Y n)
    (f : G C W X m) :
    gc C h (gc C g f) =
      cast (congrArg (G C W Z) (Nat.add_assoc k n m)) (gc C (gc C h g) f) := by
  simp only [gc, gradeCast, imapTr, imapComp, compTrLeft, trTr, imapSum C n m h,
    compTrMid, C.comp_assoc]
  erw [gradeCast C (X := W) (Y := Z) (Nat.add_assoc k n m), trTr]

lemma gcIdLeft {X Y : C.Obj} {m : Nat} (f : G C X Y m) :
    cast (congrArg (G C X Y) (Nat.zero_add m)) (gc C (m := m) (n := 0) (C.id Y) f) = f := by
  unfold gc
  erw [gradeCast C (X := X) (Y := Y) (Nat.zero_add m), trTr, imapId, C.id_comp]
  rfl

lemma gcIdR {X Y : C.Obj} {n : Nat} (f : G C X Y n) : gc C (m := 0) (n := n) f (C.id X) = f := by
  change C.comp f (C.id X) = f
  exact C.comp_id f

def pt {X Y : C.Obj} (n : Nat) : G C X Y n :=
  C.comp (C.fromZero (iterSusp C n Y)) (C.toZero X)

lemma zeroLeft {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (pt C (X := Y) (Y := Z) 0) f = pt C (X := X) (Y := Z) 0 := by
  change C.comp (C.comp (C.fromZero Z) (C.toZero Y)) f = _
  rw [← C.comp_assoc, C.toZero_unique (C.comp (C.toZero Y) f)]
  rfl

lemma zeroRight {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (pt C (X := X) (Y := Y) 0) = pt C (X := X) (Y := Z) 0 := by
  change C.comp g (C.comp (C.fromZero Y) (C.toZero X)) = _
  rw [C.comp_assoc, C.fromZero_unique (C.comp g (C.fromZero Y))]
  rfl

@[simp] lemma trPt {X Y X' Y' : C.Obj} (p : X = X') (q : Y = Y') :
    tr C p q (pt C (X := X) (Y := Y) 0) = pt C (X := X') (Y := Y') 0 := by
  cases p; cases q; rfl

lemma suspInj {X Y : C.Obj} : Function.Injective (@C.suspMap X Y) := by
  intro f g h
  have he := congrArg (fun t => C.comp (C.unitInv Y) (C.comp (C.loopMap t) (C.unit X))) h
  simpa only [C.unit_nat, C.comp_assoc, C.unit_inv, C.id_comp] using he

lemma loopInj {X Y : C.Obj} : Function.Injective (@C.loopMap X Y) := by
  intro f g h
  have he := congrArg (fun t => C.comp (C.comp (C.counit Y) (C.suspMap t)) (C.counitInv X)) h
  simpa only [← C.counit_nat, ← C.comp_assoc, C.counit_inv, C.comp_id] using he

lemma iterZeroIn (n : Nat) {X : C.Obj} (f g : C.Hom X (iterSusp C n C.zero)) : f = g := by
  induction n generalizing X with
  | zero => exact (C.toZero_unique f).trans (C.toZero_unique g).symm
  | succ n ih =>
    change C.Hom X (C.suspObj (iterSusp C n C.zero)) at f g
    apply loopInj C
    have h := ih (C.comp (C.unitInv _) (C.loopMap f)) (C.comp (C.unitInv _) (C.loopMap g))
    have h' := congrArg (C.comp (C.unit (iterSusp C n C.zero))) h
    erw [C.comp_assoc, C.inv_unit, C.id_comp, C.comp_assoc, C.inv_unit, C.id_comp] at h'
    exact h'

lemma imapPt (n : Nat) {X Y : C.Obj} :
    imap C n (pt C (X := X) (Y := Y) 0) = pt C (X := iterSusp C n X) (Y := iterSusp C n Y) 0 := by
  change imap C n (C.comp (C.fromZero Y) (C.toZero X)) = _
  rw [imapComp]
  have he := iterZeroIn C n (imap C n (C.toZero X))
    (C.comp (C.fromZero (iterSusp C n C.zero)) (C.toZero (iterSusp C n X)))
  rw [he, C.comp_assoc, C.fromZero_unique (C.comp (imap C n (C.fromZero Y)) (C.fromZero _))]
  rfl

lemma gcPtLeft {X Y Z : C.Obj} {m n : Nat} (f : G C X Y m) :
    gc C (pt C (X := Y) (Y := Z) n) f = pt C (X := X) (Y := Z) (n + m) := by
  change tr C rfl _ (C.comp (imap C m (pt C (Y := iterSusp C n Z) 0)) f) = _
  rw [imapPt]
  exact congrArg (tr C rfl (iterSum C n m Z)) (zeroLeft C (Z := iterSusp C m (iterSusp C n Z)) f) |>.trans (trPt C rfl _)

lemma gcPtRight {X Y Z : C.Obj} {m n : Nat} (g : G C Y Z n) :
    gc C g (pt C (X := X) (Y := Y) m) = pt C (X := X) (Y := Z) (n + m) := by
  change tr C rfl _ (C.comp (imap C m g) (pt C (Y := iterSusp C m Y) 0)) = _
  rw [zeroRight]
  exact trPt C rfl _

def shiftF {X Y : C.Obj} {n : Nat} (f : G C X (C.suspObj Y) n) : G C X Y (n+1) :=
  tr C rfl (iterComm C C.suspObj (fun _ => rfl) n Y).symm f

def shiftB {X Y : C.Obj} {n : Nat} (f : G C X Y (n+1)) : G C X (C.suspObj Y) n :=
  tr C rfl (iterComm C C.suspObj (fun _ => rfl) n Y) f

lemma shiftNat {W X Y : C.Obj} {m n : Nat} (g : G C X (C.suspObj Y) n)
    (f : G C W X m) : shiftF C (gc C g f) =
      cast (congrArg (G C W Y) (Nat.succ_add n m)) (gc C (shiftF C g) f) := by
  unfold shiftF gc
  erw [gradeCast C (X := W) (Y := Y) (Nat.succ_add n m)]
  erw [imapTr, compTrLeft, trTr, trTr, trTr]

def gs {X Y : C.Obj} {n : Nat} (f : G C X Y n) : G C (C.suspObj X) (C.suspObj Y) n :=
  tr C rfl (iterComm C C.suspObj (fun _ => rfl) n Y) (C.suspMap f)

lemma gsComp {X Y Z : C.Obj} {m n : Nat} (g : G C Y Z n) (f : G C X Y m) :
    gs C (gc C g f) = gc C (gs C g) (gs C f) := by
  have he := imapTr C m rfl (iterComm C C.suspObj (fun _ => rfl) n Z) (C.suspMap g)
  rw [imapComm, trTr] at he
  change gs C (gc C g f) =
    tr C rfl (iterSum C n m (C.suspObj Z)) (C.comp (imap C m (gs C g)) (gs C f))
  change _ = tr C rfl _ (C.comp (imap C m (tr C rfl _ (C.suspMap g))) (gs C f))
  rw [he]
  change _ = tr C rfl _ (C.comp (tr C _ _ (C.suspMap (imap C m g)))
    (tr C rfl (iterComm C C.suspObj (fun _ => rfl) m Y) (C.suspMap f)))
  rw [compTrMid, trTr]
  unfold gs gc
  erw [suspTr, C.susp_comp, trTr]

lemma cancelUnit {X Y : C.Obj} (f : C.Hom X (C.loopObj (C.suspObj Y))) :
    C.comp (C.unit Y) (C.comp (C.unitInv Y) f) = f := by
  rw [C.comp_assoc, C.inv_unit, C.id_comp]

def unSusp {X Y : C.Obj} (f : C.Hom (C.suspObj X) (C.suspObj Y)) : C.Hom X Y :=
  C.comp (C.unitInv Y) (C.comp (C.loopMap f) (C.unit X))

lemma suspUnSusp {X Y : C.Obj} (f : C.Hom (C.suspObj X) (C.suspObj Y)) :
    C.suspMap (unSusp C f) = f := by
  apply loopInj C
  have he := C.unit_nat (unSusp C f)
  rw [unSusp, cancelUnit] at he
  have he' := congrArg (fun t => C.comp t (C.unitInv X)) he
  simpa only [unSusp, ← C.comp_assoc, C.inv_unit, C.comp_id] using he'

def conjugate {X Y : C.Obj} {n : Nat} (f : G C X Y n) :
    G C (C.suspObj (C.loopObj X)) (C.suspObj (C.loopObj Y)) n :=
  C.comp (imap C n (C.counitInv Y)) (C.comp f (C.counit X))

lemma conjugateComp {X Y Z : C.Obj} {m n : Nat} (g : G C Y Z n) (f : G C X Y m) :
    conjugate C (gc C g f) = gc C (conjugate C g) (conjugate C f) := by
  unfold conjugate gc
  rw [imapSum C n m (C.counitInv Z)]
  erw [compTrLeft, compTrMid]
  simp only [imapComp, ← C.comp_assoc]
  have he (t : C.Hom (C.suspObj (C.loopObj X)) (iterSusp C m Y)) :
      C.comp (imap C m (C.counit Y)) (C.comp (imap C m (C.counitInv Y)) t) = t := by
    rw [C.comp_assoc, ← imapComp, C.counit_inv, imapId, C.id_comp]
  rw [he]

def gl {X Y : C.Obj} {n : Nat} (f : G C X Y n) :
    G C (C.loopObj X) (C.loopObj Y) n :=
  unSusp C (tr C rfl (iterComm C C.suspObj (fun _ => rfl) n (C.loopObj Y)).symm
    (conjugate C f))

lemma gsGl {X Y : C.Obj} {n : Nat} (f : G C X Y n) : gs C (gl C f) = conjugate C f := by
  unfold gs gl
  erw [suspUnSusp, trTr]
  rfl

lemma gsInj {X Y : C.Obj} {n : Nat} : Function.Injective (@gs C X Y n) := by
  intro f g h
  apply suspInj C
  unfold gs at h
  have he := congrArg (tr C rfl (iterComm C C.suspObj (fun _ => rfl) n Y).symm) h
  simpa only [trTr, trRefl] using he

lemma glZero {X Y : C.Obj} (f : C.Hom X Y) : gl C (n := 0) f = C.loopMap f := by
  apply (gsInj C (X := C.loopObj X) (Y := C.loopObj Y) (n := 0))
  calc
    gs C (gl C (n := 0) f) = conjugate C (n := 0) f := gsGl C (n := 0) f
    _ = gs C (n := 0) (C.loopMap f) := by
      change C.comp (C.counitInv Y) (C.comp f (C.counit X)) = C.suspMap (C.loopMap f)
      rw [C.counit_nat, C.comp_assoc, C.inv_counit, C.id_comp]

def enriched : SpecEnrichedCat where
  Obj := C.Obj
  Map := G C
  pt _ _ := pt C
  id := C.id
  comp := gc C
  id_comp := gcIdLeft C
  comp_id := gcIdR C
  comp_assoc := gcAssoc C
  comp_pt_left := gcPtLeft C
  comp_pt_right := gcPtRight C
  zero := C.zero
  toZero_unique f := iterZeroIn C _ f _
  fromZero_unique f := (C.fromZero_unique f).trans (C.fromZero_unique _).symm
  suspObj := C.suspObj
  suspMap := gs C
  susp_id := C.susp_id
  susp_comp := gsComp C
  loopObj := C.loopObj
  loopMap := gl C
  loop_id X := (glZero C (C.id X)).trans (C.loop_id X)
  loop_comp g f := by
    apply gsInj
    rw [gsGl, gsComp, gsGl, gsGl, conjugateComp]
  unit := C.unit
  unitInv := C.unitInv
  unit_inv := C.unit_inv
  inv_unit := C.inv_unit
  unit_nat f := by
    change C.comp (gl C (n := 0) (C.suspMap f)) (C.unit _) = _
    erw [glZero]
    exact C.unit_nat f
  counit := C.counit
  counitInv := C.counitInv
  counit_inv := C.counit_inv
  inv_counit := C.inv_counit
  counit_nat f := by
    change C.comp f (C.counit _) = C.comp (C.counit _) (C.suspMap (gl C (n := 0) f))
    erw [glZero]
    exact C.counit_nat f
  shiftFwd := shiftF C
  shiftBwd := shiftB C
  shift_bwd_fwd f := by unfold shiftF shiftB; erw [trTr]; rfl
  shift_fwd_bwd f := by unfold shiftF shiftB; erw [trTr]; rfl
  shift_nat_left := shiftNat C

def spectralEquiv (E : SpecEnrichedCat) (X Y : E.Obj) (m : Nat) :
    (n : Nat) → E.Map X (specIterSusp E n Y) m ≃ E.Map X Y (m+n)
  | 0 => Equiv.refl _
  | n+1 =>
    let e : E.Map X (E.suspObj (specIterSusp E n Y)) m ≃
        E.Map X (specIterSusp E n Y) (m+1) :=
      ⟨E.shiftFwd, E.shiftBwd, E.shift_bwd_fwd, E.shift_fwd_bwd⟩
    (e.trans (spectralEquiv E X Y (m+1) n)).trans
      (Equiv.cast (congrArg (E.Map X Y) (Nat.succ_add m n)))

def yo (Y : C.Obj) : SpecPresheaf C where
  val A n := G C A Y n
  pt A n := pt C (X := A) n
  gmap f x := gc C x f
  gmap_id _ _ := gcIdR C
  gmap_comp g f x := C.comp_assoc x g f
  gmap_pt f := gcPtLeft C f

lemma postNat {X Y A B : C.Obj} {m n : Nat} (h : C.Hom X Y)
    (f : G C A B m) (x : G C B X n) :
    C.comp (imap C (n+m) h) (gc C x f) = gc C (C.comp (imap C n h) x) f := by
  rw [imapSum C n m h]
  unfold gc
  erw [compTrMid, imapComp, C.comp_assoc]

def yoMap {X Y : C.Obj} (h : C.Hom X Y) : SpecPresheafHom (yo C X) (yo C Y) where
  app _ n x := C.comp (imap C n h) x
  nat f x := postNat C h f x
  pres_pt _ _ := zeroRight C _

lemma homExt {F G : SpecPresheaf C} (h k : SpecPresheafHom F G) (p : h.app = k.app) :
    h = k := by cases h; cases k; cases p; rfl

def eval {X Y : C.Obj} (h : SpecPresheafHom (yo C X) (yo C Y)) : C.Hom X Y :=
  h.app X 0 (C.id X)

lemma evalLeft {X Y : C.Obj} (h : SpecPresheafHom (yo C X) (yo C Y)) :
    yoMap C (eval C h) = h := by
  apply homExt
  funext A n x
  have he := h.nat (A := A) (B := X) (m := n) (n := 0) x (C.id X)
  change h.app A (0+n) (gc C (C.id X) x) = gc C (eval C h) x at he
  have hh (k : Nat) (p : 0+n = k) :
      cast (congrArg (G C A Y) p) (h.app A (0+n) (gc C (C.id X) x)) =
        h.app A k (cast (congrArg (G C A X) p) (gc C (C.id X) x)) := by
    cases p
    rfl
  have hh' := (hh n (Nat.zero_add n)).symm.trans
    (congrArg (cast (congrArg (G C A Y) (Nat.zero_add n))) he)
  erw [gcIdLeft] at hh'
  change C.comp (imap C n (eval C h)) x = _
  refine Eq.trans ?_ hh'.symm
  unfold gc
  erw [gradeCast C (X := A) (Y := Y) (Nat.zero_add n), trTr]
  rfl

lemma zeroIso : SpecPresheafIso (yo C C.zero) (zeroPresheaf C) := by
  refine ⟨⟨fun _ _ _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ n _ => pt C n, fun f _ => (gcPtLeft C f).symm, fun _ _ => rfl⟩,
    fun _ n x => iterZeroIn C n _ x, fun _ _ x => by cases x; rfl⟩

lemma isoOfMap {F G : SpecPresheaf C} (h : SpecPresheafHom F G)
    (inv : ∀ A n, G.val A n → F.val A n)
    (l : ∀ A n x, inv A n (h.app A n x) = x)
    (r : ∀ A n y, h.app A n (inv A n y) = y) : SpecPresheafIso F G := by
  have inj (A n) : Function.Injective (h.app A n) := fun x y he =>
    (l A n x).symm.trans ((congrArg (inv A n) he).trans (l A n y))
  refine ⟨h, ⟨inv, ?_, ?_⟩, l, r⟩
  · intro A B m n f x
    apply inj
    rw [r, h.nat, r]
  · intro A n
    apply inj
    rw [r, h.pres_pt]

lemma suspIso (Y : C.Obj) : SpecPresheafIso (yo C (C.suspObj Y)) (shiftPresheaf (yo C Y)) := by
  refine isoOfMap C ⟨fun _ _ => shiftF C, fun f x => shiftNat C x f, ?_⟩
    (fun _ _ => shiftB C) ?_ ?_
  · intro A n
    exact trPt C rfl _
  · intro A n x
    change shiftB C (shiftF C (X := A) (Y := Y) (n := n) x) = x
    unfold shiftF shiftB
    erw [trTr]
    rfl
  · intro A n x
    change shiftF C (shiftB C (X := A) (Y := Y) (n := n) x) = x
    unfold shiftF shiftB
    erw [trTr]
    rfl

def homComp {F G H : SpecPresheaf C} (g : SpecPresheafHom G H)
    (f : SpecPresheafHom F G) : SpecPresheafHom F H where
  app A n x := g.app A n (f.app A n x)
  nat a x := by rw [f.nat, g.nat]
  pres_pt A n := by rw [f.pres_pt, g.pres_pt]

lemma loopIso (Y : C.Obj) : SpecPresheafIso (shiftPresheaf (yo C (C.loopObj Y))) (yo C Y) := by
  obtain ⟨f, g, l, r⟩ := suspIso C (C.loopObj Y)
  refine ⟨homComp C (yoMap C (C.counit Y)) g, homComp C f (yoMap C (C.counitInv Y)), ?_, ?_⟩
  · intro A n x
    change f.app A n (C.comp (imap C n (C.counitInv Y))
      (C.comp (imap C n (C.counit Y)) (g.app A n x))) = x
    erw [C.comp_assoc, ← imapComp, C.inv_counit, imapId, C.id_comp, r]
  · intro A n x
    change C.comp (imap C n (C.counit Y))
      (g.app A n (f.app A n (C.comp (imap C n (C.counitInv Y)) x))) = x
    erw [l, C.comp_assoc, ← imapComp, C.counit_inv, imapId, C.id_comp]

end OMA.P_mo_483387

open OMA.P_mo_483387

theorem OMA.solution : type_of% @OMA.S_mo_483387.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S U
    exact ⟨sub U, rfl, fun _ _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
  · intro C
    exact ⟨enriched C, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  · intro E
    have e (X Y : E.Obj) (n : Nat) : E.Map X (specIterSusp E n Y) 0 ≃ E.Map X Y n :=
      (spectralEquiv E X Y 0 n).trans (Equiv.cast (congrArg (E.Map X Y) (Nat.zero_add n)))
    exact ⟨underlying E, rfl, fun X Y n => e X Y n, fun X Y n => (e X Y n).symm,
      fun _ _ => rfl, fun _ => rfl, fun X Y n => (e X Y n).left_inv,
      fun X Y n => (e X Y n).right_inv⟩
  · intro C
    refine ⟨yo C, fun {_ _} => eval C, fun {_ _} => yoMap C, evalLeft C, ?_, ?_, ?_,
      zeroIso C, suspIso C, loopIso C⟩
    · intro X Y f
      exact C.comp_id f
    · intro X A n x
      change C.comp (imap C n (C.id X)) x = x
      erw [imapId, C.id_comp]
    · intro X Y Z g f A n x
      change C.comp (imap C n (C.comp g f)) x = C.comp (imap C n g) (C.comp (imap C n f) x)
      erw [imapComp, C.comp_assoc]
