import OMAStatements.S_mo_425985
import Mathlib.Tactic

open OMA.S_mo_425985

namespace OMA.P_mo_425985

theorem az (G : AbGrp) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem diffzero (G : AbGrp) {x y : G.carrier} (h : G.add x (G.neg y) = G.zero) : x = y := by
  have e := congrArg (fun z => G.add z y) h
  rwa [G.add_assoc, G.add_comm (G.neg y), G.add_neg_cancel, az, G.zero_add] at e

theorem fzero (G H : AbGrp) (f : G.carrier → H.carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) : f G.zero = H.zero := by
  have h := hf G.zero G.zero
  rw [G.zero_add] at h
  have e := congrArg (fun z => H.add z (H.neg (f G.zero))) h
  rw [H.add_neg_cancel, H.add_assoc, H.add_neg_cancel, az] at e
  exact e.symm

@[simp] theorem cz (M : MixedComplex) {a b : Int} (h : a = b) :
    mCast M h (M.obj a).zero = (M.obj b).zero := by cases h; rfl

theorem ca (M : MixedComplex) {a b : Int} (h : a = b) (x y : (M.obj a).carrier) :
    mCast M h ((M.obj a).add x y) = (M.obj b).add (mCast M h x) (mCast M h y) := by
  cases h; rfl

@[simp] theorem cc (M : MixedComplex) {a b c : Int} (h : a = b) (g : b = c)
    (x : (M.obj a).carrier) : mCast M g (mCast M h x) = mCast M (h.trans g) x := by
  cases h; cases g; rfl

@[simp] theorem cr (M : MixedComplex) (a : Int) (x : (M.obj a).carrier) :
    mCast M rfl x = x := rfl

def dc (M : MixedComplex) {a b : Int} (h : a - 1 = b) (x : (M.obj a).carrier) :=
  mCast M h (M.d a x)

def bc (M : MixedComplex) {a b : Int} (h : a + 1 = b) (x : (M.obj a).carrier) :=
  mCast M h (M.B a x)

theorem da (M : MixedComplex) {a b : Int} (h : a-1=b) (x y : (M.obj a).carrier) :
    dc M h ((M.obj a).add x y) = (M.obj b).add (dc M h x) (dc M h y) := by
  simp [dc, M.d_add, ca]

theorem ba (M : MixedComplex) {a b : Int} (h : a+1=b) (x y : (M.obj a).carrier) :
    bc M h ((M.obj a).add x y) = (M.obj b).add (bc M h x) (bc M h y) := by
  simp [bc, M.B_add, ca]

@[simp] theorem dz (M : MixedComplex) {a b : Int} (h : a-1=b) :
    dc M h (M.obj a).zero = (M.obj b).zero := by
  rw [dc, fzero _ _ _ (M.d_add a), cz]

theorem dd (M : MixedComplex) {a b c : Int} (h : a-1=b) (g : b-1=c) (x : (M.obj a).carrier) :
    dc M g (dc M h x) = (M.obj c).zero := by
  subst b; simp [dc, M.d_sq]

theorem bb (M : MixedComplex) {a b c : Int} (h : a+1=b) (g : b+1=c) (x : (M.obj a).carrier) :
    bc M g (bc M h x) = (M.obj c).zero := by
  subst b; simp [bc, M.B_sq]

theorem cross (M : MixedComplex) {a b c z : Int} (hb : a+1=b) (hc : a-1=c)
    (gb : b-1=z) (gc : c+1=z) (x : (M.obj a).carrier) :
    (M.obj z).add (dc M gb (bc M hb x)) (bc M gc (dc M hc x)) = (M.obj z).zero := by
  subst b; subst c
  have e : a = z := by omega
  cases e
  exact M.dB_anticomm a x

theorem df (M : MixedComplex) (n : Int) (x : TateChain M n) (j : Int) :
    tateDiff M n x j = (M.obj (n-1+2*j)).add
      (dc M (by omega) (x j)) (bc M (by omega) (x (j-1))) := rfl

theorem dt (M : MixedComplex) (h : HasTrivialAction M) (n : Int) (x : TateChain M n) (j : Int) :
    tateDiff M n x j = dc M (by omega) (x j) := by
  rw [df, bc, h, cz, az]

theorem dz_iff (M : MixedComplex) {a b : Int} (h : a-1=b) (x : (M.obj a).carrier) :
    dc M h x = (M.obj b).zero ↔ M.d a x = (M.obj (a-1)).zero := by
  subst b; rfl

theorem tc (M : MixedComplex) (h : HasTrivialAction M) (n : Int) (x : TateChain M n) :
    tateDiff M n x = tateZero M (n-1) ↔ ∀ j, M.d (n+2*j) (x j) = (M.obj (n+2*j-1)).zero := by
  constructor
  · intro hx j
    have e := congrFun hx j
    rw [dt M h] at e
    exact (dz_iff M _ _).mp e
  · intro hx
    funext j
    rw [dt M h]
    exact (dz_iff M _ _).mpr (hx j)

def put {f : Int → Type} (z : ∀ j, f j) (k : Int) (v : f k) (j : Int) : f j :=
  if h : k = j then h ▸ v else z j

@[simp] theorem put_same {f : Int → Type} (z : ∀ j, f j) (k : Int) (v : f k) :
    put z k v k = v := by simp [put]

theorem bd_cast (M : MixedComplex) {a b c : Int} (ha : a = c+1) (hb : a-1=b)
    (hc : b=c) (v : (M.obj a).carrier) :
    mCast M hc (dc M hb v) = mCast M (Int.add_sub_cancel c 1) (M.d (c+1) (mCast M ha v)) := by
  cases ha
  cases hb
  rfl

theorem bd_coord (M : MixedComplex) (ht : HasTrivialAction M) (n j : Int) (b : TateChain M (n+1)) :
    mCast M (by rw [Int.add_sub_cancel]) (tateDiff M (n+1) b j) =
      mCast M (Int.add_sub_cancel (n+2*j) 1)
        (M.d (n+2*j+1) (mCast M (by omega) (b j))) := by
  rw [dt M ht]
  exact bd_cast M _ _ _ _

theorem retracts (M : MixedComplex) (ht : HasTrivialAction M) (n k : Int) :
    ∃ (p : TateHomology M n → ChainHomology M (n+2*k))
      (s : ChainHomology M (n+2*k) → TateHomology M n),
      (∀ c, p (s c) = c) ∧
      (∀ j c, j ≠ k → ∃ q : TateHomology M n → ChainHomology M (n+2*j),
        q (s c) = chainHomZero M (n+2*j)) := by
  let p (j : Int) : TateHomology M n → ChainHomology M (n+2*j) :=
    Quot.lift (fun x : TateCycle M n => Quot.mk _ ⟨x.val j, (tc M ht n x.val).mp x.property j⟩)
      (by
        intro x y h
        obtain ⟨b, hb⟩ := h
        apply Quot.sound
        refine ⟨mCast M (by omega) (b j), ?_⟩
        exact (bd_coord M ht n j b).symm.trans (congrFun hb j))
  let s : ChainHomology M (n+2*k) → TateHomology M n :=
    Quot.lift (fun x : ChainCycle M (n+2*k) =>
      Quot.mk _ ⟨put (tateZero M n) k x.val, (tc M ht _ _).mpr (by
        intro j
        by_cases e : k=j
        · subst j; simpa [put] using x.property
        · simp [put, e, tateZero, fzero _ _ _ (M.d_add (n+2*j))])⟩)
      (by
        intro x y h
        obtain ⟨b, hb⟩ := h
        apply Quot.sound
        let b' : TateChain M (n+1) := fun j =>
          mCast M (by omega) (put (fun i => (M.obj (n+2*i+1)).zero) k b j)
        refine ⟨b', funext fun j => ?_⟩
        change mCast M _ (tateDiff M (n+1) b' j) =
          (M.obj (n+2*j)).add (put (tateZero M n) k x.val j)
            ((M.obj (n+2*j)).neg (put (tateZero M n) k y.val j))
        rw [bd_coord M ht]
        by_cases e : k=j
        · subst j; simpa [b', put] using hb
        · simp [b', put, e, tateZero, fzero _ _ _ (M.d_add (n+2*j+1)), AbGrp.add_neg_cancel])
  refine ⟨p k, s, ?_, fun j c h => ⟨p j, ?_⟩⟩
  · intro c
    induction c using Quot.ind with
    | mk x =>
      change Quot.mk (ChainHomRel M _) ⟨put (tateZero M n) k x.val k, _⟩ = Quot.mk _ x
      exact congrArg (Quot.mk _) (Subtype.ext (put_same _ _ _))
  · induction c using Quot.ind with
    | mk x =>
      change Quot.mk (ChainHomRel M _) ⟨put (tateZero M n) k x.val j, _⟩ = chainHomZero M _
      unfold chainHomZero
      exact congrArg (Quot.mk _) (Subtype.ext (by simp [put, Ne.symm h, tateZero]))

theorem degenerate (M : MixedComplex) (ht : HasTrivialAction M) (n p : Int) (x : TateChain M n)
    (hx : IsSpecCycle M n p 1 x) :
    ∃ y : TateChain M n, InFilt M n p y ∧
      InFilt M n (p+1) (tateAdd M n x (tateNeg M n y)) ∧
      tateDiff M n y = tateZero M (n-1) ∧ (∀ r, IsSpecCycle M n p r y) := by
  let y : TateChain M n := put (tateZero M n) p (x p)
  have fy : InFilt M n p y := fun j hj => by simp [y, put, tateZero, show p ≠ j by omega]
  have dy : tateDiff M n y = tateZero M (n-1) := by
    funext j
    rw [dt M ht]
    by_cases e : p=j
    · subst j
      have h := hx.2 p (by omega)
      rw [dt M ht] at h
      simpa [y, put, tateZero] using h
    · simp [y, put, e, tateZero]
  refine ⟨y, fy, ?_, dy, fun r => ⟨fy, by rw [dy]; intro j hj; rfl⟩⟩
  intro j hj
  by_cases e : p=j
  · subst j; simp [tateAdd, tateNeg, y, put, AbGrp.add_neg_cancel]
  · simp [tateAdd, tateNeg, y, put, e, tateZero, hx.1 j (by omega), AbGrp.add_neg_cancel]

theorem em_d (A : AbGrp) (n : Int) (x : TateChain (emMixed A) n) :
    tateDiff (emMixed A) n x = tateZero (emMixed A) (n-1) := by
  funext j
  rw [dt (emMixed A) (fun _ _ => rfl)]
  exact cz _ _

theorem em_rel (A : AbGrp) (n : Int) (x y : TateCycle (emMixed A) n)
    (h : TateHomRel (emMixed A) n x y) : x = y := by
  obtain ⟨b, hb⟩ := h
  apply Subtype.ext
  funext j
  have e := congrFun hb j
  simp only [em_d, tateZero, cz, tateAdd, tateNeg] at e
  exact diffzero _ e.symm

theorem em_op (A : AbGrp) {a : Int} (h : a ≠ 0)
    (x y : (emObj A a).carrier) : x = y := by
  revert x y
  unfold emObj
  rw [if_neg h]
  intro x y
  cases x; cases y; rfl

theorem em_result (A : AbGrp) (k : Int) :
    (∃ (p : TateHomology (emMixed A) (2*k) → A.carrier)
       (s : A.carrier → TateHomology (emMixed A) (2*k)),
      (∀ a, p (s a) = a) ∧ (∀ c, s (p c) = c)) ∧
    (∀ c : TateHomology (emMixed A) (2*k+1), c = tateHomZero (emMixed A) (2*k+1)) := by
  let e : ((emMixed A).obj (2*k+2*(-k))).carrier = A.carrier := by
    change (emObj A (2*k+2*(-k))).carrier = A.carrier
    rw [show 2*k+2*(-k)=0 by omega, emObj, if_pos rfl]
  let p : TateHomology (emMixed A) (2*k) → A.carrier :=
    Quot.lift (fun x : TateCycle (emMixed A) (2*k) => cast e (x.val (-k)))
      (fun x y h => congrArg (fun z : TateCycle (emMixed A) (2*k) => cast e (z.val (-k))) (em_rel A _ x y h))
  let s : A.carrier → TateHomology (emMixed A) (2*k) := fun a =>
    Quot.mk _ ⟨put (tateZero (emMixed A) (2*k)) (-k) (cast e.symm a), em_d _ _ _⟩
  refine ⟨⟨p, s, ?_, ?_⟩, ?_⟩
  · intro a
    change cast e (put (tateZero (emMixed A) (2*k)) (-k) (cast e.symm a) (-k)) = a
    simp [put]
  · intro c
    induction c using Quot.ind with
    | mk x =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      funext j
      change put (tateZero (emMixed A) (2*k)) (-k) (cast e.symm (cast e (x.val (-k)))) j = x.val j
      by_cases h : j = -k
      · subst j; simp [put]
      · exact em_op A (by omega) _ _
  · intro c
    induction c using Quot.ind with
    | mk x =>
      unfold tateHomZero
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      funext j
      exact em_op A (by omega) _ _

abbrev Z : AbGrp where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel x := by omega

theorem const_cast {a b : Int} (h : a = b) (x : Int) :
    (Eq.rec (motive := fun _ _ => Z.carrier) x h) = x := by cases h; rfl

abbrev circle : MixedComplex where
  obj := fun _ => Z
  d _ _ := 0
  d_add _ _ _ := rfl
  d_sq _ _ := rfl
  B n x := if n % 2 = 0 then x else 0
  B_add n x y := by
    change (if n % 2 = 0 then x+y else 0) =
      (if n % 2 = 0 then x else 0) + (if n % 2 = 0 then y else 0)
    split <;> rfl
  B_sq n x := by
    change (if (n+1)%2=0 then (if n%2=0 then x else 0) else 0) = 0
    by_cases h : n%2=0
    · simp [show (n+1)%2 ≠ 0 by omega]
    · simp [h]
  dB_anticomm n x := by
    change (Eq.rec (motive := fun _ _ => Z.carrier) 0 (Int.add_sub_cancel n 1)) +
      (Eq.rec (motive := fun _ _ => Z.carrier)
        (if (n-1)%2=0 then 0 else 0) (Int.sub_add_cancel n 1)) = 0
    rw [const_cast, const_cast]
    split <;> rfl

theorem circle_cast {a b : Int} (h : a=b) (x : (circle.obj a).carrier) :
    mCast circle h x = x := by cases h; rfl

theorem circle_diff (n : Int) (x : TateChain circle n) (j : Int) :
    tateDiff circle n x j = (if n%2=0 then x (j-1) else 0) := by
  rw [df, dc, bc, circle_cast, circle_cast]
  change 0 + (if (n+2*(j-1))%2=0 then x (j-1) else 0) = _
  rw [Int.zero_add, show (n+2*(j-1))%2=n%2 by omega]

theorem circle_result : ¬ HasTrivialAction circle ∧
    (∃ c : ChainHomology circle 0, c ≠ chainHomZero circle 0) ∧
    (∀ n (c : TateHomology circle n), c = tateHomZero circle n) := by
  refine ⟨fun h => (by decide : (1 : Int) ≠ 0) (h 0 1), ⟨Quot.mk _ ⟨1, rfl⟩, ?_⟩, ?_⟩
  · let p : ChainHomology circle 0 → Int :=
      Quot.lift (fun x : ChainCycle circle 0 => x.val) (by
        intro x y h
        obtain ⟨b, hb⟩ := h
        rw [circle_cast] at hb
        exact diffzero Z hb.symm)
    intro h
    exact (by decide : (1 : Int) ≠ 0) (congrArg p h)
  · intro n c
    induction c using Quot.ind with
    | mk x =>
      unfold tateHomZero
      apply Quot.sound
      by_cases h : n%2=0
      · have hx : ∀ j : Int, x.val j = (0 : Int) := fun j => by
          have e := congrFun x.property (j+1)
          rw [circle_diff, if_pos h, Int.add_sub_cancel] at e
          exact e
        refine ⟨tateZero circle (n+1), funext fun j => ?_⟩
        rw [circle_cast, circle_diff]
        change (if (n+1)%2=0 then (0 : Int) else 0) = x.val j + -0
        rw [hx]
        split <;> rfl
      · let b : TateChain circle (n+1) := fun j => x.val (j+1)
        refine ⟨b, funext fun j => ?_⟩
        rw [circle_cast, circle_diff, if_pos (show (n+1)%2=0 by omega)]
        change x.val ((j-1)+1) = _
        rw [Int.sub_add_cancel]
        change x.val j = x.val j + -0
        exact (Int.add_zero _).symm

end OMA.P_mo_425985

open OMA.P_mo_425985

theorem OMA.solution : type_of% @OMA.S_mo_425985.main := by
  refine ⟨?_, fun M h => ⟨degenerate M h, retracts M h⟩, em_result, ⟨circle, circle_result⟩⟩
  intro M n x
  funext j
  simp only [df, da, ba, dd, bb, AbGrp.zero_add, az, tateZero]
  exact cross M _ _ _ _ _
