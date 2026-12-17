import OMAStatements.S_mo_377568
import Mathlib.Data.Nat.Find

open OMA.S_mo_377568

namespace OMA.P_mo_377568

theorem mulZero (R : IntDomain) (x : R.carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_zero]
  have h' := congrArg (R.add (R.neg (R.mul x R.zero))) h
  simpa only [← R.add_assoc, R.add_left_neg, R.zero_add] using h'

theorem sumSingle (R : IntDomain) (t : Nat → R.carrier) (k : Nat)
    (h : ∀ i, i ≠ k → t i = R.zero) (n : Nat) :
    finSum R n t = if k < n then t k else R.zero := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih]
    by_cases he : n = k
    · subst n
      simp [R.zero_add]
    · simp only [h n he, R.add_zero]
      by_cases hk : k < n
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]

theorem top (R : IntDomain) (f : Poly R) (hf : f.coeff 0 ≠ R.zero) :
    ∃ d, f.coeff d ≠ R.zero ∧ ∀ k, d < k → f.coeff k = R.zero := by
  classical
  let n := Nat.find f.finite_support
  have hn := Nat.find_spec f.finite_support
  have hp : n ≠ 0 := fun h => hf (hn 0 (by omega))
  refine ⟨n - 1, ?_, fun k hk => hn k (by omega)⟩
  intro hz
  have hb : ∀ k, n - 1 ≤ k → f.coeff k = R.zero := by
    intro k hk
    by_cases h : k = n - 1
    · rwa [h]
    · exact hn k (by omega)
  have hle := Nat.find_min' f.finite_support hb
  change n ≤ n - 1 at hle
  omega

theorem constants (R : IntDomain) (u : PolyUnit R) :
    ∃ c : OMA.S_mo_377568.Units R, PolyEq u.val (constPolyUnit R c).val := by
  have hunit := u.val_inv 0
  change R.add R.zero (R.mul (u.val.coeff 0) (u.inv.coeff 0)) = R.one at hunit
  rw [R.zero_add] at hunit
  have ha : u.val.coeff 0 ≠ R.zero := by
    intro h
    rw [h, R.mul_comm, mulZero] at hunit
    exact R.zero_ne_one hunit
  have hb : u.inv.coeff 0 ≠ R.zero := by
    intro h
    rw [h, mulZero] at hunit
    exact R.zero_ne_one hunit
  obtain ⟨a, ha, habitat⟩ := top R u.val ha
  obtain ⟨b, hb, hib⟩ := top R u.inv hb
  have h := u.val_inv (a + b)
  unfold polyMulCoeff at h
  rw [sumSingle R _ a (by
    intro i hi
    by_cases hai : a < i
    · rw [habitat i hai, R.mul_comm, mulZero]
    · rw [hib (a + b - i) (by omega), mulZero]), if_pos (by omega),
    Nat.add_sub_cancel_left] at h
  have hz : a + b = 0 := by
    cases hs : a + b with
    | zero => rfl
    | succ n =>
      rw [hs] at h
      exact ((R.mul_eq_zero _ _ h).elim ha hb).elim
  refine ⟨⟨_, _, hunit⟩, ?_⟩
  intro k
  cases k with
  | zero => rfl
  | succ k => exact habitat _ (by omega)

theorem motFiber : IsMotHomotopyFiberSeq (MotMap.id ptMot) gmBasepointMap := by
  intro R
  refine ⟨fun n _ => ?_, fun _ => ?_, ?_, ?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih => exact ih ()
  · exact Quot.mk _ ⟨(), Units.one R, rfl, rfl⟩
  · intro x
    cases x
    rfl
  · intro a b _
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        cases x
        cases y
        rfl
  · intro y
    refine ⟨Quot.mk _ (), ?_⟩
    induction y using Quot.ind with
    | _ y =>
      obtain ⟨e, p, _, hp⟩ := y
      cases e
      change p = Units.one R at hp
      subst p
      rfl

abbrev src (K : PointedKan) (e : K.obj 1) := K.face (1 : Fin 2) e
abbrev dst (K : PointedKan) (e : K.obj 1) := K.face (0 : Fin 2) e
abbrev side (K : PointedKan) (i : Fin 3) (s : K.obj 2) := K.face i s

theorem triSrc (K : PointedKan) (s : K.obj 2) :
    src K (side K 1 s) = src K (side K 2 s) :=
  (K.face_face (1 : Fin 2) 1 s (by decide)).symm

theorem triDst (K : PointedKan) (s : K.obj 2) :
    dst K (side K 1 s) = dst K (side K 0 s) :=
  K.face_face (0 : Fin 2) 0 s (by decide)

theorem triMid (K : PointedKan) (s : K.obj 2) :
    dst K (side K 2 s) = src K (side K 0 s) :=
  K.face_face (0 : Fin 2) 1 s (by decide)

theorem related (K : PointedKan) (h : ∀ a b : Pi0 K, a = b) (x : K.obj 0) :
    PathRel K K.pt x := by
  let f : Pi0 K → Prop := Quot.lift (PathRel K K.pt) (by
    intro x y ⟨e, es, et⟩
    apply propext
    constructor
    · rintro ⟨a, asrc, adst⟩
      obtain ⟨s, h0, h2⟩ := K.fill2_1 e a (es.trans adst.symm)
      exact ⟨side K 1 s, (triSrc K s).trans ((congrArg (src K) h2).trans asrc),
        (triDst K s).trans ((congrArg (dst K) h0).trans et)⟩
    · rintro ⟨a, asrc, adst⟩
      obtain ⟨s, h0, h1⟩ := K.fill2_2 e a (et.trans adst.symm)
      exact ⟨side K 2 s, (triSrc K s).symm.trans ((congrArg (src K) h1).trans asrc),
        (triMid K s).trans ((congrArg (src K) h0).trans es)⟩)
  change f (Quot.mk _ x)
  rw [h (Quot.mk _ x) (Quot.mk _ K.pt)]
  exact ⟨K.degen 0 K.pt, K.face_degen_succ 0 K.pt, K.face_degen_eq 0 K.pt⟩

theorem bzEq {n : Nat} {x y : BZ.obj n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

theorem bzVertex (x y : BZ.obj 0) : x = y := by
  apply bzEq
  funext k
  have hk : k = (0 : Fin 1) := Fin.ext (by have := k.isLt; omega)
  subst k
  exact x.zero_eq.trans y.zero_eq.symm

abbrev charge (e : BZ.obj 1) : Int := e.val 1

theorem chargeDeg : charge (BZ.degen 0 BZ.pt) = 0 := rfl

theorem chargeAdd (s : BZ.obj 2) :
    charge (side BZ 1 s) = charge (side BZ 2 s) + charge (side BZ 0 s) := by
  change s.val 2 - s.val 0 = (s.val 1 - s.val 0) + (s.val 2 - s.val 1)
  omega

theorem chargeMap (f : PointedMap B BZ) (s : B.obj 2) :
    charge (f.toFun 1 (side B 1 s)) =
      charge (f.toFun 1 (side B 2 s)) + charge (f.toFun 1 (side B 0 s)) := by
  rw [f.map_face, f.map_face, f.map_face]
  exact chargeAdd _

theorem chargeZero (f : PointedMap B BZ) : charge (f.toFun 1 (B.degen 0 B.pt)) = 0 := by
  rw [f.map_degen, f.map_pt]
  exact chargeDeg

def loopCharge (f : PointedMap B BZ) : Pi1 B → Int :=
  Quot.lift (fun e => charge (f.toFun 1 e.edge)) (by
    rintro x y ⟨s, h2, h1, h0⟩
    have h := chargeMap f s
    change side B 2 s = x.edge at h2
    change side B 1 s = y.edge at h1
    change side B 0 s = B.degen (0 : Fin 1) B.pt at h0
    rw [h2, h1, h0, chargeZero, Int.add_zero] at h
    exact h.symm)

theorem obstruction (p : PointedMap E B) (q : PointedMap B BZ)
    (hc : IsContractible E)
    (hs : ∀ z : Pi1 BZ, ∃ x : Pi1 B, mapPi1 q x = z)
    (i : PointedMap F E) (hf : IsContractible F) :
    ¬ IsHomotopyFiberSeq i p := by
  classical
  intro ⟨_, comp, _, _, surj⟩
  let f := PointedMap.comp q p
  let c := fun e => charge (f.toFun 1 e)
  have loop0 (e : Loop E) : c e.edge = 0 := by
    let z : Loop E := ⟨E.degen 0 E.pt, E.face_degen_succ 0 E.pt, E.face_degen_eq 0 E.pt⟩
    have h := congrArg (loopCharge f) (hc.2 (Quot.mk _ e) (Quot.mk _ z))
    exact h.trans (chargeZero f)
  let a := fun x => Classical.choose (related E hc.1 x)
  have asrc x : src E (a x) = E.pt := (Classical.choose_spec (related E hc.1 x)).1
  have adst x : dst E (a x) = x := (Classical.choose_spec (related E hc.1 x)).2
  have same (e : E.obj 1) (x : E.obj 0) (h1 : src E e = E.pt) (h0 : dst E e = x) :
      c e = c (a x) := by
    obtain ⟨s, hs0, hs1⟩ := E.fill2_2 e (a x) (h0.trans (adst x).symm)
    have h2 := loop0 ⟨side E 2 s, (triSrc E s).symm.trans ((congrArg (src E) hs1).trans (asrc x)),
      (triMid E s).trans ((congrArg (src E) hs0).trans h1)⟩
    have h := chargeMap f s
    change side E 0 s = e at hs0
    change side E 1 s = a x at hs1
    rw [hs0, hs1] at h
    change c (a x) = c (side E 2 s) + c e at h
    rw [h2, Int.zero_add] at h
    exact h.symm
  have shift (e : E.obj 1) : c (a (dst E e)) = c (a (src E e)) + c e := by
    obtain ⟨s, hs0, hs2⟩ := E.fill2_1 e (a (src E e)) (adst _).symm
    have h := chargeMap f s
    change side E 0 s = e at hs0
    change side E 2 s = a (src E e) at hs2
    rw [hs0, hs2] at h
    exact (same (side E 1 s) _ ((triSrc E s).trans ((congrArg (src E) hs2).trans (asrc _)))
      ((triDst E s).trans (congrArg (dst E) hs0))).symm.trans h
  let g : Pi0Hofib p → Int := Quot.lift (fun x => c (a x.ptE) + charge (q.toFun 1 x.pathB)) (by
    rintro x y ⟨e, s, he1, he0, h2, h0, h1⟩
    have h := shift e
    have k := chargeMap q s
    change src E e = x.ptE at he1
    change dst E e = y.ptE at he0
    rw [he0, he1] at h
    change side B 2 s = p.toFun 1 e at h2
    change side B 0 s = y.pathB at h0
    change side B 1 s = x.pathB at h1
    rw [h2, h0, h1] at k
    change charge (q.toFun 1 x.pathB) = c e + charge (q.toFun 1 y.pathB) at k
    omega)
  have allEqual (x y : Pi0Hofib p) : x = y := by
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    exact congrArg comp (hf.1 a b)
  let loopLift (e : Loop B) : HofibObj p :=
    ⟨E.pt, e.edge, e.src_eq.trans p.map_pt.symm, e.tgt_eq⟩
  let z : Loop B := ⟨B.degen 0 B.pt, B.face_degen_succ 0 B.pt, B.face_degen_eq 0 B.pt⟩
  have allZero (e : Loop B) : charge (q.toFun 1 e.edge) = 0 := by
    have h := congrArg g (allEqual (Quot.mk _ (loopLift e)) (Quot.mk _ (loopLift z)))
    change c (a E.pt) + charge (q.toFun 1 e.edge) =
      c (a E.pt) + charge (q.toFun 1 (B.degen 0 B.pt)) at h
    rw [chargeZero] at h
    omega
  let one : Loop BZ := ⟨⟨fun k => Int.ofNat k.val, rfl⟩, bzVertex _ _, bzVertex _ _⟩
  obtain ⟨x, hx⟩ := hs (Quot.mk _ one)
  revert hx
  induction x using Quot.ind with
  | _ e =>
    intro he
    have h := congrArg (loopCharge (PointedMap.id BZ)) he
    change charge (q.toFun 1 e.edge) = (1 : Int) at h
    rw [allZero e] at h
    omega

def zeroBZ (n : Nat) : BZ.obj n := ⟨fun _ => 0, rfl⟩

abbrev PowObj {A : Type} (z : A) (n : Nat) :=
  {f : A → BZ.obj n // f z = zeroBZ n}

theorem powFill {A : Type} {z : A} {i j : Fin 3} (a b : PowObj z 1)
    (h : ∀ k, ∃ s : BZ.obj 2, side BZ i s = a.val k ∧ side BZ j s = b.val k) :
    ∃ s : PowObj z 2, (∀ k, side BZ i (s.val k) = a.val k) ∧
      (∀ k, side BZ j (s.val k) = b.val k) := by
  classical
  refine ⟨⟨fun k => if k = z then zeroBZ 2 else Classical.choose (h k), by simp⟩, ?_, ?_⟩
  · intro k
    change side BZ i (if k = z then zeroBZ 2 else Classical.choose (h k)) = a.val k
    by_cases hk : k = z
    · rw [if_pos hk, hk, a.property]
      rfl
    · rw [if_neg hk]
      exact (Classical.choose_spec (h k)).1
  · intro k
    change side BZ j (if k = z then zeroBZ 2 else Classical.choose (h k)) = b.val k
    by_cases hk : k = z
    · rw [if_pos hk, hk, b.property]
      rfl
    · rw [if_neg hk]
      exact (Classical.choose_spec (h k)).2

def power {A : Type} (z : A) : PointedKan where
  obj := PowObj z
  face := fun i x => ⟨fun k => BZ.face i (x.val k), by
    change BZ.face i (x.val z) = _
    rw [x.property]
    rfl⟩
  degen := fun i x => ⟨fun k => BZ.degen i (x.val k), by
    change BZ.degen i (x.val z) = _
    rw [x.property]
    rfl⟩
  face_face := fun i j x h => Subtype.ext (funext fun k => BZ.face_face i j (x.val k) h)
  face_degen_eq := fun i x => Subtype.ext (funext fun k => BZ.face_degen_eq i (x.val k))
  face_degen_succ := fun i x => Subtype.ext (funext fun k => BZ.face_degen_succ i (x.val k))
  pt := ⟨fun _ => BZ.pt, rfl⟩
  fill2_0 := fun a b h => by
    obtain ⟨s, ha, hb⟩ := powFill (i := 1) (j := 2) a b fun k =>
      BZ.fill2_0 (a.val k) (b.val k) (congrArg (fun x : PowObj z 0 => x.val k) h)
    exact ⟨s, Subtype.ext (funext ha), Subtype.ext (funext hb)⟩
  fill2_1 := fun a b h => by
    obtain ⟨s, ha, hb⟩ := powFill (i := 0) (j := 2) a b fun k =>
      BZ.fill2_1 (a.val k) (b.val k) (congrArg (fun x : PowObj z 0 => x.val k) h)
    exact ⟨s, Subtype.ext (funext ha), Subtype.ext (funext hb)⟩
  fill2_2 := fun a b h => by
    obtain ⟨s, ha, hb⟩ := powFill (i := 0) (j := 1) a b fun k =>
      BZ.fill2_2 (a.val k) (b.val k) (congrArg (fun x : PowObj z 0 => x.val k) h)
    exact ⟨s, Subtype.ext (funext ha), Subtype.ext (funext hb)⟩

def integers : IntDomain where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_ne_one := by decide
  mul_eq_zero := fun _ _ => Int.mul_eq_zero.mp

abbrev Mark (X : MotSpace) :=
  {a : (X.eval integers).obj 0 → Bool // a (X.eval integers).pt = false}

def zeroMark (X : MotSpace) : Mark X := ⟨fun _ => false, rfl⟩

def pullMark (f : MotMap X Y) (a : Mark Y) : Mark X :=
  ⟨fun x => a.val ((f.app integers).toFun 0 x), by
    change a.val ((f.app integers).toFun 0 (X.eval integers).pt) = false
    rw [(f.app integers).map_pt, a.property]⟩

def realMap (f : MotMap X Y) : PointedMap (power (zeroMark X)) (power (zeroMark Y)) where
  toFun := fun n x => ⟨fun a => x.val (pullMark f a), x.property⟩
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

def markGM : Mark GmMot :=
  ⟨fun u => decide ((show Int from u.val) ≠ 1), rfl⟩

theorem markNe : markGM ≠ zeroMark GmMot := by
  let u : OMA.S_mo_377568.Units integers := ⟨(-1 : Int), (-1 : Int), rfl⟩
  intro h
  have h' := congrArg (fun a : Mark GmMot => a.val u) h
  change true = false at h'
  cases h'

def evalGM : PointedMap (power (zeroMark GmMot)) BZ where
  toFun := fun _ x => x.val markGM
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

theorem powVertex {A : Type} {z : A} (x y : (power z).obj 0) : x = y :=
  Subtype.ext (funext fun k => bzVertex (x.val k) (y.val k))

theorem loopEq {K : PointedKan} {a b : Loop K} (h : a.edge = b.edge) : a = b := by
  cases a
  cases b
  cases h
  rfl

def realization : ComplexRealization where
  realizeObj := fun X => power (zeroMark X)
  realizeMap := realMap
  realize_id := fun _ _ _ => rfl
  realize_comp := fun _ _ _ _ => rfl
  realize_pt := by
    have hm (k : Mark ptMot) : k = zeroMark ptMot := by
      apply Subtype.ext
      funext x
      cases x
      exact k.property
    have hs {n : Nat} (x y : (power (zeroMark ptMot)).obj n) : x = y := by
      apply Subtype.ext
      funext k
      rw [hm k, x.property, y.property]
    constructor
    · intro x y
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b => rw [hs a b]
    · intro x y
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b =>
          congr 1
          cases a
          cases b
          congr 1
          apply hs
  realize_Gm_to_BZ := evalGM
  realize_Gm_pi1_surj := by
    classical
    intro z
    induction z using Quot.ind with
    | _ e =>
      let a : (power (zeroMark GmMot)).obj 1 :=
        ⟨fun k => if k = markGM then e.edge else zeroBZ 1, by simp [Ne.symm markNe]⟩
      refine ⟨Quot.mk _ ⟨a, powVertex _ _, powVertex _ _⟩, ?_⟩
      change Quot.mk (LoopRel BZ) (mapLoop evalGM ⟨a, powVertex _ _, powVertex _ _⟩) = _
      have he : (mapLoop evalGM ⟨a, powVertex _ _, powVertex _ _⟩).edge = e.edge := if_pos rfl
      apply congrArg (Quot.mk (LoopRel BZ))
      exact loopEq he

end OMA.P_mo_377568

open OMA.P_mo_377568

theorem OMA.solution : type_of% @OMA.S_mo_377568.main := by
  have h (T : ComplexRealization) := obstruction (T.realizeMap gmBasepointMap) T.realize_Gm_to_BZ
    T.realize_pt T.realize_Gm_pi1_surj (T.realizeMap (MotMap.id ptMot)) T.realize_pt
  refine ⟨constants, fun R a b h => h 0, motFiber, h, ?_, ⟨realization⟩⟩
  intro T
  exact ⟨_, _, _, _, _, motFiber, h T⟩
