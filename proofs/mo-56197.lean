import OMAStatements.S_mo_56197
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_56197

namespace OMA.P_mo_56197

variable {C : CartClosedEqCat} {V W X Y Z : C.Obj}

@[local simp] theorem assoc (h : C.Hom Y Z) (g : C.Hom X Y) (f : C.Hom W X) :
    C.comp (C.comp h g) f = C.comp h (C.comp g f) := C.comp_assoc h g f
@[local simp] theorem leftId (f : C.Hom X Y) : C.comp (C.id Y) f = f := C.id_comp f
@[local simp] theorem rightId (f : C.Hom X Y) : C.comp f (C.id X) = f := C.comp_id f
@[local simp] theorem fstPair (x : C.Hom W X) (y : C.Hom W Y) :
    C.comp C.fst (C.pair x y) = x := C.fst_pair x y
@[local simp] theorem sndPair (x : C.Hom W X) (y : C.Hom W Y) :
    C.comp C.snd (C.pair x y) = y := C.snd_pair x y
@[local simp] theorem pairEta (h : C.Hom W (C.prod X Y)) :
    C.pair (C.comp C.fst h) (C.comp C.snd h) = h := C.pair_unique h
@[local simp] theorem pairId : C.pair (C.fst : C.Hom (C.prod X Y) X) C.snd =
    C.id (C.prod X Y) := by simpa using pairEta (C.id (C.prod X Y))
@[local simp] theorem pairComp (x : C.Hom W X) (y : C.Hom W Y) (v : C.Hom V W) :
    C.comp (C.pair x y) v = C.pair (C.comp x v) (C.comp y v) := by
  simpa only [← assoc, fstPair, sndPair] using (C.pair_unique (C.comp (C.pair x y) v)).symm

def atPair (f : C.Hom (C.prod X Y) Z) (x : C.Hom W X) (y : C.Hom W Y) :=
  C.comp f (C.pair x y)

def neutral (B : AbObj C) (X : C.Obj) := C.comp B.unit (C.toTerm X)

def pointGroup (B : AbObj C) (X : C.Obj) : CommGroup (C.Hom X B.carrier) where
  mul := convMor B
  one := neutral B X
  inv := C.comp B.inv
  mul_assoc x y z := by
    change convMor B (convMor B x y) z = convMor B x (convMor B y z)
    simpa [convMor, prodMap, assocProd] using
      congrArg (fun h => C.comp h (C.pair (C.pair x y) z)) B.mul_assoc
  mul_comm x y := by
    change convMor B x y = convMor B y x
    simpa [convMor, swap] using
      (congrArg (fun h => C.comp h (C.pair x y)) B.mul_comm).symm
  one_mul x := by
    change convMor B (neutral B X) x = x
    have eq := C.toTerm_unique (C.comp (C.toTerm B.carrier) x) (C.toTerm X)
    simpa [convMor, neutral, eq] using congrArg (fun h => C.comp h x) B.mul_unit_left
  mul_one x := by
    change convMor B x (neutral B X) = x
    have eq := C.toTerm_unique (C.comp (C.toTerm B.carrier) x) (C.toTerm X)
    simpa [convMor, neutral, swap, eq] using calc
      C.comp B.mul (C.pair x (neutral B X)) =
          C.comp (C.comp B.mul (swap B.carrier B.carrier)) (C.pair (neutral B X) x) := by
            simp [swap]
      _ = x := by
        rw [B.mul_comm]
        simpa [neutral, eq] using congrArg (fun h => C.comp h x) B.mul_unit_left
  inv_mul_cancel x := by
    change convMor B (C.comp B.inv x) x = neutral B X
    have eq := C.toTerm_unique (C.comp (C.toTerm B.carrier) x) (C.toTerm X)
    simpa [convMor, neutral, eq] using congrArg (fun h => C.comp h x) B.mul_inv_left

def uncur (g : C.Hom X (C.exp Y Z)) : C.Hom (C.prod X Y) Z :=
  C.comp C.eval (prodMap g (C.id Y))

@[local simp] theorem uncCurry (f : C.Hom (C.prod X Y) Z) :
    uncur (C.curry f) = f := by simpa [uncur, prodMap] using C.eval_curry f

@[local simp] theorem curryUnc (g : C.Hom X (C.exp Y Z)) :
    C.curry (uncur g) = g := by simpa [uncur, prodMap] using C.curry_unique g

theorem unc_inj {f g : C.Hom X (C.exp Y Z)} (h : uncur f = uncur g) : f = g := by
  simpa using congrArg C.curry h

@[local simp] theorem uncComp (f : C.Hom X (C.exp Y Z)) (x : C.Hom W X)
    (w : C.Hom V W) (y : C.Hom V Y) :
    atPair (uncur (C.comp f x)) w y = atPair (uncur f) (C.comp x w) y := by
  simp [atPair, uncur, prodMap]

abbrev Good (A B : AbObj C) (f : C.Hom (C.prod X A.carrier) B.carrier) :=
  ∀ (W : C.Obj) (x : C.Hom W X) (a b : C.Hom W A.carrier),
    atPair f x (convMor A a b) = convMor B (atPair f x a) (atPair f x b)

theorem good_iff (A B : AbObj C) (g : C.Hom X (C.exp A.carrier B.carrier)) :
    Good A B (uncur g) ↔ C.comp (mulPresLhs A B) g = C.comp (mulPresRhs A B) g := by
  have point (W : C.Obj) (x : C.Hom W X) (a b : C.Hom W A.carrier) :
      (atPair (uncur (C.comp (mulPresLhs A B) g)) x (C.pair a b) =
       atPair (uncur (C.comp (mulPresRhs A B) g)) x (C.pair a b)) ↔
      (atPair (uncur g) x (convMor A a b) =
       convMor B (atPair (uncur g) x a) (atPair (uncur g) x b)) := by
    simp only [uncComp, mulPresLhs, mulPresRhs, uncCurry]
    simp [atPair, uncur, prodMap, convMor]
  constructor
  · intro h
    apply unc_inj
    simpa [atPair] using (point _ C.fst (C.comp C.fst C.snd) (C.comp C.snd C.snd)).mpr
      (h _ C.fst (C.comp C.fst C.snd) (C.comp C.snd C.snd))
  · intro h W x a b
    exact (point W x a b).mp (by rw [h])

variable (A B : AbObj C)

abbrev Carrier := C.eqObj (mulPresLhs A B) (mulPresRhs A B)
def incl : C.Hom (Carrier A B) (C.exp A.carrier B.carrier) :=
  C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
def ev := uncur (incl A B)

theorem evGood : Good A B (ev A B) :=
  (good_iff A B _).mpr (C.eq_cond _ _)

def lift (f : C.Hom (C.prod X A.carrier) B.carrier) (h : Good A B f) :
    C.Hom X (Carrier A B) :=
  C.eqLift (mulPresLhs A B) (mulPresRhs A B) (C.curry f)
    ((good_iff A B _).mp (by simpa using h))

@[local simp] theorem evalLift (f : C.Hom (C.prod X A.carrier) B.carrier)
    (h : Good A B f) (x : C.Hom W X) (a : C.Hom W A.carrier) :
    atPair (ev A B) (C.comp (lift A B f h) x) a = atPair f x a := by
  rw [ev, ← uncComp, show C.comp (incl A B) (lift A B f h) = C.curry f from
    C.eqIncl_eqLift _ _ _ _]
  simp

theorem extEv {f g : C.Hom X (Carrier A B)}
    (h : ∀ (W : C.Obj) (x : C.Hom W X) (a : C.Hom W A.carrier),
      atPair (ev A B) (C.comp f x) a = atPair (ev A B) (C.comp g x) a) : f = g := by
  apply C.eqLift_unique (mulPresLhs A B) (mulPresRhs A B)
  apply unc_inj
  simpa only [atPair, pairId, rightId, incl] using (show
      atPair (uncur (C.comp (incl A B) f)) C.fst C.snd =
      atPair (uncur (C.comp (incl A B) g)) C.fst C.snd by
    simpa [ev] using h _ C.fst C.snd)

def prodEval (x : C.Hom X (Carrier A B)) (a : C.Hom X A.carrier) :=
  atPair (ev A B) x a

def mulBody : C.Hom (C.prod (C.prod (Carrier A B) (Carrier A B)) A.carrier) B.carrier :=
  convMor B (prodEval A B (C.comp C.fst C.fst) C.snd)
    (prodEval A B (C.comp C.snd C.fst) C.snd)

def invBody : C.Hom (C.prod (Carrier A B) A.carrier) B.carrier :=
  C.comp B.inv (ev A B)

theorem mulGood : Good A B (mulBody A B) := by
  intro W x a b
  simp only [mulBody, prodEval, atPair, convMor, assoc, pairComp, fstPair, sndPair]
  change convMor B (atPair (ev A B) (C.comp C.fst x) (convMor A a b))
      (atPair (ev A B) (C.comp C.snd x) (convMor A a b)) = _
  rw [evGood A B, evGood A B]
  letI := pointGroup B W
  exact @mul_mul_mul_comm (C.Hom W B.carrier) _ _ _ _ _

theorem unitGood : Good A B (neutral B (C.prod C.term A.carrier)) := by
  intro W x a b
  have ht (v : C.Hom W A.carrier) :
      atPair (neutral B (C.prod C.term A.carrier)) x v = neutral B W := by
    simp only [atPair, neutral, assoc]
    rw [C.toTerm_unique (C.comp (C.toTerm _) _) (C.toTerm W)]
  simp only [ht]
  letI := pointGroup B W
  exact (one_mul (1 : C.Hom W B.carrier)).symm

theorem invGood : Good A B (invBody A B) := by
  intro W x a b
  simp only [invBody, atPair, assoc]
  change C.comp B.inv (atPair (ev A B) x (convMor A a b)) = _
  rw [evGood A B]
  letI := pointGroup B W
  exact (@mul_inv_rev (C.Hom W B.carrier) _ _ _).trans
    (@mul_comm (C.Hom W B.carrier) _ _ _)

def hm := lift A B (mulBody A B) (mulGood A B)
def hu := lift A B _ (unitGood A B)
def hi := lift A B (invBody A B) (invGood A B)

@[local simp] theorem evMul (x y : C.Hom W (Carrier A B)) (a : C.Hom W A.carrier) :
    atPair (ev A B) (C.comp (hm A B) (C.pair x y)) a =
      convMor B (atPair (ev A B) x a) (atPair (ev A B) y a) := by
  rw [hm, evalLift]
  simp [mulBody, prodEval, atPair, convMor]

@[local simp] theorem evInv (x : C.Hom W (Carrier A B)) (a : C.Hom W A.carrier) :
    atPair (ev A B) (C.comp (hi A B) x) a = C.comp B.inv (atPair (ev A B) x a) := by
  rw [hi, evalLift]
  simp [invBody, atPair]

@[local simp] theorem evUnit (x : C.Hom W C.term) (a : C.Hom W A.carrier) :
    atPair (ev A B) (C.comp (hu A B) x) a = neutral B W := by
  rw [hu, evalLift]
  simp only [atPair, neutral, assoc]
  rw [C.toTerm_unique (C.comp (C.toTerm _) _) (C.toTerm W)]

abbrev internal : AbObj C where
  carrier := Carrier A B
  mul := hm A B
  unit := hu A B
  inv := hi A B
  mul_assoc := by
    apply extEv A B
    intro W x a
    have hx := evMul A B (C.comp C.fst (C.comp C.fst x)) (C.comp C.snd (C.comp C.fst x)) a
    rw [pairEta] at hx
    simp [prodMap, assocProd, hx]
    letI := pointGroup B W
    exact @mul_assoc (C.Hom W B.carrier) _ _ _ _
  mul_comm := by
    apply extEv A B
    intro W x a
    have hx := evMul A B (C.comp C.fst x) (C.comp C.snd x) a
    rw [pairEta] at hx
    simp [swap, hx]
    letI := pointGroup B W
    exact @mul_comm (C.Hom W B.carrier) _ _ _
  mul_unit_left := by
    apply extEv A B
    intro W x a
    simp
    letI := pointGroup B W
    exact @one_mul (C.Hom W B.carrier) _ _
  mul_inv_left := by
    apply extEv A B
    intro W x a
    simp
    letI := pointGroup B W
    exact @inv_mul_cancel (C.Hom W B.carrier) _ _

theorem hom_iff {D K : AbObj C} (f : C.Hom D.carrier K.carrier) :
    (C.comp f D.mul = C.comp K.mul (prodMap f f)) ↔
    ∀ (W : C.Obj) (x y : C.Hom W D.carrier),
      C.comp f (convMor D x y) = convMor K (C.comp f x) (C.comp f y) := by
  constructor
  · intro h W x y
    simpa [convMor, prodMap] using congrArg (fun m => C.comp m (C.pair x y)) h
  · intro h
    simpa [convMor, prodMap] using h _ C.fst C.snd

def LeftGood (D : AbObj C) (f : C.Hom (C.prod D.carrier A.carrier) B.carrier) :=
  ∀ (W : C.Obj) (x y : C.Hom W D.carrier) (a : C.Hom W A.carrier),
    atPair f (convMor D x y) a = convMor B (atPair f x a) (atPair f y a)

theorem left_iff (D : AbObj C) (f : C.Hom (C.prod D.carrier A.carrier) B.carrier) :
    LeftGood A B D f ↔
    C.comp f (prodMap D.mul (C.id A.carrier)) =
      convMor B (atPair f (C.comp C.fst C.fst) C.snd) (atPair f (C.comp C.snd C.fst) C.snd) := by
  constructor
  · intro h
    simpa [atPair, convMor, prodMap] using h _ (C.comp C.fst C.fst) (C.comp C.snd C.fst) C.snd
  · intro h W x y a
    simpa [atPair, convMor, prodMap] using congrArg (fun m => C.comp m (C.pair (C.pair x y) a)) h

theorem right_iff (f : C.Hom (C.prod X A.carrier) B.carrier) :
    Good A B f ↔
    C.comp f (prodMap (C.id X) A.mul) =
      convMor B (atPair f C.fst (C.comp C.fst C.snd)) (atPair f C.fst (C.comp C.snd C.snd)) := by
  constructor
  · intro h
    simpa [atPair, convMor, prodMap] using h _ C.fst (C.comp C.fst C.snd) (C.comp C.snd C.snd)
  · intro h W x a b
    simpa [atPair, convMor, prodMap] using congrArg (fun m => C.comp m (C.pair x (C.pair a b))) h

@[local simp] theorem evalComp (f : C.Hom X (Carrier A B)) (x : C.Hom W X)
    (a : C.Hom W A.carrier) :
    atPair (atPair (ev A B) (C.comp f C.fst) C.snd) x a =
      atPair (ev A B) (C.comp f x) a := by simp [atPair]

theorem evalConv (f g : C.Hom X (Carrier A B)) (x : C.Hom W X)
    (a : C.Hom W A.carrier) :
    atPair (ev A B) (C.comp (convMor (internal A B) f g) x) a =
      convMor B (atPair (ev A B) (C.comp f x) a) (atPair (ev A B) (C.comp g x) a) := by
  simp only [convMor, internal, assoc, pairComp, evMul]

def toBilin {D : AbObj C} (f : AbHom D (internal A B)) : BilinMap D A B where
  toHom := atPair (ev A B) (C.comp f.toHom C.fst) C.snd
  bilin_left := (left_iff A B D _).mp (by
    intro W x y a
    simp only [evalComp, (hom_iff (D := D) (K := internal A B) f.toHom).mp f.map_mul]
    simpa only [rightId] using evalConv A B (C.comp f.toHom x) (C.comp f.toHom y) (C.id W) a)
  bilin_right := (right_iff A B _).mp (by
    intro W x a b
    simp only [evalComp, evGood A B _ (C.comp f.toHom x) a b])

def fromBilin {D : AbObj C} (f : BilinMap D A B) : AbHom D (internal A B) where
  toHom := lift A B f.toHom ((right_iff A B _).mpr f.bilin_right)
  map_mul := (hom_iff (D := D) (K := internal A B) _).mpr (by
    intro W x y
    apply extEv A B
    intro V v a
    change atPair (ev A B) (C.comp (C.comp (lift A B _ _) _) v) a = _
    simp only [assoc, evalLift, evalConv]
    have h := (left_iff A B D _).mpr f.bilin_left V (C.comp x v) (C.comp y v) a
    simpa [atPair, convMor] using h)

theorem homExt {D K : AbObj C} {f g : AbHom D K} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

theorem bilinExt {D : AbObj C} {f g : BilinMap D A B} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

theorem fromTo {D : AbObj C} (f : AbHom D (internal A B)) :
    fromBilin A B (toBilin A B f) = f := by
  apply homExt
  apply extEv A B
  intro W x a
  simp [fromBilin, toBilin]

theorem toFrom {D : AbObj C} (f : BilinMap D A B) :
    toBilin A B (fromBilin A B f) = f := by
  apply bilinExt A B
  simp only [toBilin, fromBilin, evalLift]
  simp [atPair]

theorem toConv {D : AbObj C} (f g k : AbHom D (internal A B))
    (h : k.toHom = convMor (internal A B) f.toHom g.toHom) :
    (toBilin A B k).toHom = convMor B (toBilin A B f).toHom (toBilin A B g).toHom := by
  simp only [toBilin, h, evalConv]

def glTo (g : C.Hom C.term (Carrier A B)) : AbHom A B where
  toHom := atPair (ev A B) (C.comp g (C.toTerm A.carrier)) (C.id A.carrier)
  map_mul := (hom_iff _).mpr (by
    intro W x y
    have ht (v : C.Hom W A.carrier) :
        C.comp (C.toTerm A.carrier) v = C.toTerm W := C.toTerm_unique _ _
    simpa [atPair, ht] using evGood A B W (C.comp g (C.toTerm W)) x y)

def glFrom (f : AbHom A B) : C.Hom C.term (Carrier A B) :=
  lift A B (C.comp f.toHom C.snd) (by
    intro W x a b
    simpa [atPair] using (hom_iff f.toHom).mp f.map_mul W a b)

theorem glFromTo (g : C.Hom C.term (Carrier A B)) : glFrom A B (glTo A B g) = g := by
  apply extEv A B
  intro W x a
  have ht : C.comp (C.toTerm A.carrier) a = x := C.toTerm_unique _ _
  rw [glFrom, evalLift]
  simp [glTo, atPair, ht]

theorem glToFrom (f : AbHom A B) : glTo A B (glFrom A B f) = f := by
  apply homExt
  change atPair (ev A B) (C.comp (glFrom A B f) (C.toTerm A.carrier)) (C.id A.carrier) = _
  simp [glFrom]
  simp [atPair]

theorem glConv (g k : C.Hom C.term (Carrier A B)) :
    (glTo A B (grouplikeMul (internal A B) g k)).toHom =
      convMor B (glTo A B g).toHom (glTo A B k).toHom := by
  exact evalConv A B g k (C.toTerm A.carrier) (C.id A.carrier)

end OMA.P_mo_56197

open OMA.P_mo_56197

theorem OMA.solution : type_of% @OMA.S_mo_56197.main := by
  intro C A B
  refine ⟨internal A B, rfl, ?_, ⟨glTo A B, glFrom A B, glFromTo A B, glToFrom A B,
    glConv A B⟩, ?_⟩
  · intro D
    exact ⟨toBilin A B, fromBilin A B, fromTo A B, toFrom A B, toConv A B⟩
  · intro U
    let uTo (u : AbHom U.obj (internal A B)) := glTo A B (U.toGrouplike u)
    let uFrom (f : AbHom A B) := U.fromGrouplike (A := internal A B) (glFrom A B f)
    have ul (u : AbHom U.obj (internal A B)) : uFrom (uTo u) = u := by
      simp only [uFrom, uTo, glFromTo, U.left_inv]
    have ur (f : AbHom A B) : uTo (uFrom f) = f := by
      simp only [uFrom, uTo, U.right_inv, glToFrom]
    have uc (f g k : AbHom U.obj (internal A B))
        (h : k.toHom = convMor (internal A B) f.toHom g.toHom) :
        (uTo k).toHom = convMor B (uTo f).toHom (uTo g).toHom := by
      have hh : U.toGrouplike k = grouplikeMul (internal A B) (U.toGrouplike f) (U.toGrouplike g) := by
        simp only [U.toGrouplike_def, h, grouplikeMul, convMor, assoc, pairComp]
      simpa only [uTo, ← hh] using glConv A B (U.toGrouplike f) (U.toGrouplike g)
    refine ⟨⟨fun f => uTo (fromBilin A B f), fun f => toBilin A B (uFrom f), ?_, ?_, ?_⟩,
      ⟨uTo, uFrom, ul, ur, uc⟩⟩
    · intro f
      simp only [ul, toFrom]
    · intro f
      simp only [fromTo, ur]
    · intro f g k h
      apply uc (fromBilin A B f) (fromBilin A B g) (fromBilin A B k)
      apply extEv A B
      intro W x a
      simp only [fromBilin, evalLift, evalConv, h]
      simp [convMor, atPair, assoc, pairComp]
