import OMAStatements.S_mo_460837

open OMA.S_mo_460837

namespace OMA.P_mo_460837

theorem g_add_zero (G : AbGroup) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm]; exact G.zero_add a

theorem g_add_right_neg (G : AbGroup) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg a

theorem g_cancel (G : AbGroup) {a b c : G.carrier} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

theorem g_eq_of_sub (G : AbGroup) {a b : G.carrier} (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 : G.add (G.add a (G.neg b)) b = G.add G.zero b := by rw [h]
  rw [G.add_assoc, G.add_left_neg, g_add_zero, G.zero_add] at h1
  exact h1

theorem g_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [g_add_zero] at h
  exact h

theorem g_add4 (G : AbGroup) (a b c d : G.carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h0 : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, g_add_zero]
  exact g_cancel B h0

theorem hom_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply g_cancel B (a := f.toFun a)
  rw [← f.map_add, g_add_right_neg, g_add_right_neg, hom_zero]

theorem hom_ext {A B : AbGroup} {f g : AbHom A B} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f with
  | mk f1 hf1 =>
    cases g with
    | mk g1 hg1 =>
      have : f1 = g1 := funext h
      subst this
      rfl

def isoRefl (A : AbGroup) : AbIso A A :=
  ⟨AbHom.id A, AbHom.id A, fun _ => rfl, fun _ => rfl⟩

def isoTrans {A B C : AbGroup} (i : AbIso A B) (j : AbIso B C) : AbIso A C :=
  ⟨AbHom.comp j.toHom i.toHom, AbHom.comp i.invHom j.invHom,
   fun a => by
     show i.invHom.toFun (j.invHom.toFun (j.toHom.toFun (i.toHom.toFun a))) = a
     rw [j.left_inv, i.left_inv],
   fun c => by
     show j.toHom.toFun (i.toHom.toFun (i.invHom.toFun (j.invHom.toFun c))) = c
     rw [i.right_inv, j.right_inv]⟩

def isoProd {A B C D : AbGroup} (i : AbIso A B) (j : AbIso C D) :
    AbIso (AbProd A C) (AbProd B D) :=
  ⟨⟨fun p => (i.toHom.toFun p.1, j.toHom.toFun p.2),
     fun x y => Prod.ext (i.toHom.map_add x.1 y.1) (j.toHom.map_add x.2 y.2)⟩,
   ⟨fun p => (i.invHom.toFun p.1, j.invHom.toFun p.2),
     fun x y => Prod.ext (i.invHom.map_add x.1 y.1) (j.invHom.map_add x.2 y.2)⟩,
   fun p => Prod.ext (i.left_inv p.1) (j.left_inv p.2),
   fun p => Prod.ext (i.right_inv p.1) (j.right_inv p.2)⟩

def sphereObjIso (A : AbGroup) : (b : Bool) → b = true → AbIso (sphereObj b A) A
  | true, _ => isoRefl A
  | false, h => nomatch h

def homTriv (C : ChainComplex) (n : Nat) (hcyc : ∀ x, (CycleSubgroup C n).mem x)
    (hd : ∀ y, (C.d n).toFun y = (C.obj n).zero) : AbIso (Homology C n) (C.obj n) :=
  { toHom :=
      { toFun := Quot.lift (fun z => z.1) (fun z1 z2 h => by
          obtain ⟨y, hy⟩ := h
          rw [hd] at hy
          exact g_eq_of_sub (C.obj n) hy.symm),
        map_add := fun x y => by
          induction x using Quot.ind with
          | _ z1 =>
            induction y using Quot.ind with
            | _ z2 => rfl },
    invHom :=
      { toFun := fun a => Quot.mk (QuotRel (BoundarySubgroup C n)) ⟨a, hcyc a⟩,
        map_add := fun _ _ => rfl },
    left_inv := fun x => by
      induction x using Quot.ind with
      | _ z => rfl,
    right_inv := fun _ => rfl }

def sphereIso0 (k : Nat) (A : AbGroup) : AbIso (Homology (sphereComplex (k+1) A) 0) A :=
  isoTrans (homTriv (sphereComplex (k+1) A) 0 (fun _ => trivial) (fun _ => rfl))
    (sphereObjIso A ((0:Nat) == 0 || (0:Nat) == k+1) (by simp))

def sphereIsoD (k : Nat) (A : AbGroup) : AbIso (Homology (sphereComplex (k+1) A) (k+1)) A :=
  isoTrans (homTriv (sphereComplex (k+1) A) (k+1) (fun _ => rfl) (fun _ => rfl))
    (sphereObjIso A ((k+1) == 0 || (k+1) == (k+1)) (by simp))

def pr1 {A B : AbGroup} (p : (AbProd A B).carrier) : A.carrier := p.1
def pr2 {A B : AbGroup} (p : (AbProd A B).carrier) : B.carrier := p.2
def pk {A B : AbGroup} (a : A.carrier) (b : B.carrier) : (AbProd A B).carrier := (a, b)

theorem pr1_add {A B : AbGroup} (x y : (AbProd A B).carrier) :
    pr1 ((AbProd A B).add x y) = A.add (pr1 x) (pr1 y) := rfl
theorem pr2_add {A B : AbGroup} (x y : (AbProd A B).carrier) :
    pr2 ((AbProd A B).add x y) = B.add (pr2 x) (pr2 y) := rfl
theorem pk_add {A B : AbGroup} (a c : A.carrier) (b d : B.carrier) :
    (AbProd A B).add (pk a b) (pk c d) = pk (A.add a c) (B.add b d) := rfl
theorem pk_eta {A B : AbGroup} (p : (AbProd A B).carrier) : pk (pr1 p) (pr2 p) = p := rfl
theorem pr1_pk {A B : AbGroup} (a : A.carrier) (b : B.carrier) : pr1 (pk (B := B) a b) = a := rfl
theorem pr2_pk {A B : AbGroup} (a : A.carrier) (b : B.carrier) : pr2 (pk (A := A) a b) = b := rfl

theorem algBij (A X : AbGroup) (P : AbIso X (AbProd A A)) :
    ∃ (toPair : AbHom X A → AbHom A A × AbHom A A)
      (ofPair : AbHom A A × AbHom A A → AbHom X A),
      (∀ α, ofPair (toPair α) = α) ∧ (∀ p, toPair (ofPair p) = p) := by
  refine ⟨fun α => (⟨fun a => α.toFun (P.invHom.toFun (pk a A.zero)), fun a b => ?_⟩,
                    ⟨fun a => α.toFun (P.invHom.toFun (pk A.zero a)), fun a b => ?_⟩),
          fun p => ⟨fun x => A.add (p.1.toFun (pr1 (P.toHom.toFun x))) (p.2.toFun (pr2 (P.toHom.toFun x))),
            fun x y => ?_⟩,
          fun α => ?_, fun p => ?_⟩
  · show α.toFun (P.invHom.toFun (pk (A.add a b) A.zero)) =
      A.add (α.toFun (P.invHom.toFun (pk a A.zero))) (α.toFun (P.invHom.toFun (pk b A.zero)))
    rw [← α.map_add, ← P.invHom.map_add, pk_add, A.zero_add]
  · show α.toFun (P.invHom.toFun (pk A.zero (A.add a b))) =
      A.add (α.toFun (P.invHom.toFun (pk A.zero a))) (α.toFun (P.invHom.toFun (pk A.zero b)))
    rw [← α.map_add, ← P.invHom.map_add, pk_add, A.zero_add]
  · show A.add (p.1.toFun (pr1 (P.toHom.toFun (X.add x y)))) (p.2.toFun (pr2 (P.toHom.toFun (X.add x y)))) =
      A.add (A.add (p.1.toFun (pr1 (P.toHom.toFun x))) (p.2.toFun (pr2 (P.toHom.toFun x))))
        (A.add (p.1.toFun (pr1 (P.toHom.toFun y))) (p.2.toFun (pr2 (P.toHom.toFun y))))
    rw [P.toHom.map_add, pr1_add, pr2_add, p.1.map_add, p.2.map_add, g_add4]
  · apply hom_ext
    intro x
    show A.add (α.toFun (P.invHom.toFun (pk (pr1 (P.toHom.toFun x)) A.zero)))
      (α.toFun (P.invHom.toFun (pk A.zero (pr2 (P.toHom.toFun x))))) = α.toFun x
    rw [← α.map_add, ← P.invHom.map_add, pk_add, g_add_zero, A.zero_add, pk_eta, P.left_inv]
  · refine Prod.ext (hom_ext fun a => ?_) (hom_ext fun a => ?_)
    · show A.add (p.1.toFun (pr1 (P.toHom.toFun (P.invHom.toFun (pk a A.zero)))))
        (p.2.toFun (pr2 (P.toHom.toFun (P.invHom.toFun (pk a A.zero))))) = p.1.toFun a
      rw [P.right_inv, pr1_pk, pr2_pk, hom_zero, g_add_zero]
    · show A.add (p.1.toFun (pr1 (P.toHom.toFun (P.invHom.toFun (pk A.zero a)))))
        (p.2.toFun (pr2 (P.toHom.toFun (P.invHom.toFun (pk A.zero a))))) = p.2.toFun a
      rw [P.right_inv, pr1_pk, pr2_pk, hom_zero, A.zero_add]

theorem coalgBij (A X : AbGroup) (P : AbIso X (AbProd A A)) :
    ∃ (toPair : AbHom A X → AbHom A A × AbHom A A)
      (ofPair : AbHom A A × AbHom A A → AbHom A X),
      (∀ γ, ofPair (toPair γ) = γ) ∧ (∀ p, toPair (ofPair p) = p) := by
  refine ⟨fun γ => (⟨fun a => pr1 (P.toHom.toFun (γ.toFun a)), fun a b => ?_⟩,
                    ⟨fun a => pr2 (P.toHom.toFun (γ.toFun a)), fun a b => ?_⟩),
          fun p => ⟨fun a => P.invHom.toFun (pk (p.1.toFun a) (p.2.toFun a)), fun a b => ?_⟩,
          fun γ => ?_, fun p => ?_⟩
  · show pr1 (P.toHom.toFun (γ.toFun (A.add a b))) =
      A.add (pr1 (P.toHom.toFun (γ.toFun a))) (pr1 (P.toHom.toFun (γ.toFun b)))
    rw [γ.map_add, P.toHom.map_add, pr1_add]
  · show pr2 (P.toHom.toFun (γ.toFun (A.add a b))) =
      A.add (pr2 (P.toHom.toFun (γ.toFun a))) (pr2 (P.toHom.toFun (γ.toFun b)))
    rw [γ.map_add, P.toHom.map_add, pr2_add]
  · show P.invHom.toFun (pk (p.1.toFun (A.add a b)) (p.2.toFun (A.add a b))) =
      X.add (P.invHom.toFun (pk (p.1.toFun a) (p.2.toFun a)))
        (P.invHom.toFun (pk (p.1.toFun b) (p.2.toFun b)))
    rw [← P.invHom.map_add, pk_add, p.1.map_add, p.2.map_add]
  · apply hom_ext
    intro a
    show P.invHom.toFun (pk (pr1 (P.toHom.toFun (γ.toFun a))) (pr2 (P.toHom.toFun (γ.toFun a)))) =
      γ.toFun a
    rw [pk_eta, P.left_inv]
  · refine Prod.ext (hom_ext fun a => ?_) (hom_ext fun a => ?_)
    · show pr1 (P.toHom.toFun (P.invHom.toFun (pk (p.1.toFun a) (p.2.toFun a)))) = p.1.toFun a
      rw [P.right_inv, pr1_pk]
    · show pr2 (P.toHom.toFun (P.invHom.toFun (pk (p.1.toFun a) (p.2.toFun a)))) = p.2.toFun a
      rw [P.right_inv, pr2_pk]

def rq (A : AbGroup) (a : A.carrier) : (rp2H1Functor.obj A).carrier :=
  Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 1)) ⟨a, rfl⟩

theorem rq_two (A : AbGroup) (a : A.carrier) :
    rq A (A.add a a) = (rp2H1Functor.obj A).zero :=
  Quot.sound ⟨a, by
    show A.add a a = A.add (A.add a a) (A.neg A.zero)
    rw [g_neg_zero, g_add_zero]⟩

theorem par_lemma (a b c : Int) (h : c + c = a + -b) : a % 2 = b % 2 := by omega

theorem int_two (n : Int) (h : n + n = 0) : n = 0 := by omega

def par : (rp2H1Functor.obj intAb).carrier → Int :=
  Quot.lift (fun z => Int.emod z.1 2) (fun z1 z2 h => by
    obtain ⟨y, hy⟩ := h
    exact par_lemma z1.1 z2.1 y hy)

theorem zeroIT (F : AbEndofunctor) (hsub : ∀ x y : (F.obj zeroAb).carrier, x = y) :
    ∃ (I : EndoAlg F) (T : EndoCoalg F),
      I.carrier = zeroAb ∧ T.carrier = zeroAb ∧ IsInitialAlg I ∧ IsTerminalCoalg T := by
  refine ⟨⟨zeroAb, AbHom.zero _ _⟩, ⟨zeroAb, AbHom.zero _ _⟩, rfl, rfl, ?_, ?_⟩
  · intro X
    refine ⟨⟨AbHom.zero _ _, fun x => ?_⟩, fun g a => ?_⟩
    · show X.carrier.zero = X.alg.toFun ((F.map (AbHom.zero zeroAb X.carrier)).toFun x)
      rw [hsub x (F.obj zeroAb).zero, hom_zero, hom_zero]
    · exact hom_zero g.hom
  · intro X
    exact ⟨⟨AbHom.zero _ _, fun a => hsub _ _⟩, fun g a => rfl⟩

theorem sphere_sub (d : Nat) : ∀ x y : ((sphereTotalHomology d).obj zeroAb).carrier, x = y := by
  intro x y
  have hs : ∀ (b : Bool) (u v : (sphereObj b zeroAb).carrier), u = v := by
    intro b u v
    cases b
    · cases u; cases v; rfl
    · cases u; cases v; rfl
  have hq : ∀ n (u v : (Homology (sphereComplex d zeroAb) n).carrier), u = v := by
    intro n u v
    induction u using Quot.ind with
    | _ z1 =>
      induction v using Quot.ind with
      | _ z2 => exact congrArg (Quot.mk _) (Subtype.ext (hs (n == 0 || n == d) z1.1 z2.1))
  exact Prod.ext (hq 0 _ _) (hq d _ _)

theorem rp2_sub : ∀ x y : (rp2H1Functor.obj zeroAb).carrier, x = y := by
  intro x y
  induction x using Quot.ind with
  | _ z1 =>
    induction y using Quot.ind with
    | _ z2 => exact congrArg (Quot.mk _) (Subtype.ext rfl)

theorem lambek (F : AbEndofunctor) (I : EndoAlg F) (hI : IsInitialAlg I) :
    Nonempty (AbIso (F.obj I.carrier) I.carrier) := by
  obtain ⟨f, -⟩ := hI ⟨F.obj I.carrier, F.map I.alg⟩
  obtain ⟨u, hu⟩ := hI I
  have hg : ∀ a, I.alg.toFun (f.hom.toFun a) = a := by
    intro a
    let g : EndoAlgHom I I := ⟨AbHom.comp I.alg f.hom, fun x => by
      show I.alg.toFun (f.hom.toFun (I.alg.toFun x)) =
        I.alg.toFun ((F.map (AbHom.comp I.alg f.hom)).toFun x)
      rw [F.map_comp]
      exact congrArg I.alg.toFun (f.comm x)⟩
    let e : EndoAlgHom I I := ⟨AbHom.id _, fun x => by
      show I.alg.toFun x = I.alg.toFun ((F.map (AbHom.id I.carrier)).toFun x)
      rw [F.map_id]⟩
    exact (hu g a).trans (hu e a).symm
  have hcomp : AbHom.comp I.alg f.hom = AbHom.id I.carrier := hom_ext hg
  refine ⟨⟨I.alg, f.hom, fun x => (f.comm x).trans ?_, hg⟩⟩
  show (F.map I.alg).toFun ((F.map f.hom).toFun x) = x
  rw [← F.map_comp, hcomp, F.map_id]

theorem lambekCo (F : AbEndofunctor) (T : EndoCoalg F) (hT : IsTerminalCoalg T) :
    Nonempty (AbIso T.carrier (F.obj T.carrier)) := by
  obtain ⟨f, -⟩ := hT ⟨F.obj T.carrier, F.map T.coalg⟩
  obtain ⟨u, hu⟩ := hT T
  have hg : ∀ a, f.hom.toFun (T.coalg.toFun a) = a := by
    intro a
    let g : EndoCoalgHom T T := ⟨AbHom.comp f.hom T.coalg, fun x => by
      show (F.map (AbHom.comp f.hom T.coalg)).toFun (T.coalg.toFun x) =
        T.coalg.toFun (f.hom.toFun (T.coalg.toFun x))
      rw [F.map_comp]
      exact f.comm (T.coalg.toFun x)⟩
    let e : EndoCoalgHom T T := ⟨AbHom.id _, fun x => by
      show (F.map (AbHom.id T.carrier)).toFun (T.coalg.toFun x) = T.coalg.toFun x
      rw [F.map_id]⟩
    exact (hu g a).trans (hu e a).symm
  have hcomp : AbHom.comp f.hom T.coalg = AbHom.id T.carrier := hom_ext hg
  refine ⟨⟨T.coalg, f.hom, hg, fun b => (f.comm b).symm.trans ?_⟩⟩
  show (F.map f.hom).toFun ((F.map T.coalg).toFun b) = b
  rw [← F.map_comp, hcomp, F.map_id]

end OMA.P_mo_460837

open OMA.P_mo_460837
theorem OMA.solution : type_of% @OMA.S_mo_460837.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd A
    cases d with
    | zero => exact absurd hd (Nat.lt_irrefl 0)
    | succ k =>
      exact ⟨algBij A _ (isoProd (sphereIso0 k A) (sphereIsoD k A)),
        coalgBij A _ (isoProd (sphereIso0 k A) (sphereIsoD k A))⟩
  · intro A
    refine ⟨⟨fun α => ⟨⟨fun a => α.toFun (rq A a), fun a b => α.map_add (rq A a) (rq A b)⟩,
        fun a => ?_⟩,
      fun f => ⟨Quot.lift (fun z => f.1.toFun z.1) ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · show α.toFun (rq A (A.add a a)) = A.zero
      rw [rq_two]
      exact hom_zero α
    · intro z1 z2 h
      obtain ⟨y, hy⟩ := h
      show f.1.toFun z1.1 = f.1.toFun z2.1
      apply g_eq_of_sub A
      have h2 : A.add z1.1 (A.neg z2.1) = A.add y y := hy.symm
      have h3 : f.1.toFun (A.add z1.1 (A.neg z2.1)) = A.zero :=
        (congrArg f.1.toFun h2).trans (f.2 y)
      have h4 := (f.1.map_add _ _).symm.trans h3
      exact (congrArg (A.add (f.1.toFun z1.1)) (hom_neg f.1 z2.1)).symm.trans h4
    · intro x y
      induction x using Quot.ind with
      | _ z1 =>
        induction y using Quot.ind with
        | _ z2 => exact f.1.map_add z1.1 z2.1
    · intro α
      apply hom_ext
      intro x
      induction x using Quot.ind with
      | _ z => rfl
    · intro f
      apply Subtype.ext
      apply hom_ext
      intro a
      rfl
    · intro α x
      have hx : (rp2H2Functor.obj A).add x x = (rp2H2Functor.obj A).zero := by
        induction x using Quot.ind with
        | _ z => exact congrArg (Quot.mk _) (Subtype.ext z.2)
      rw [← α.map_add, hx]
      exact hom_zero α
  · refine ⟨fun α => hom_ext fun x => ?_, ⟨AbHom.zero _ _, ⟨rq intAb, fun a b => rfl⟩, fun h => ?_⟩⟩
    · induction x using Quot.ind with
      | _ z =>
        have h1 : α.toFun (rq intAb (intAb.add z.1 z.1)) = intAb.zero :=
          (congrArg α.toFun (rq_two intAb z.1)).trans (hom_zero α)
        have h2 : α.toFun (rq intAb (intAb.add z.1 z.1)) =
            intAb.add (α.toFun (rq intAb z.1)) (α.toFun (rq intAb z.1)) :=
          α.map_add (rq intAb z.1) (rq intAb z.1)
        exact int_two (α.toFun (rq intAb z.1)) (h2.symm.trans h1)
    · have h1 := congrArg (fun g : AbHom intAb (rp2H1Functor.obj intAb) => par (g.toFun (1 : Int))) h
      have h2 : (0 : Int) % 2 = 1 % 2 := h1
      omega
  · intro K E Q A S
    refine ⟨fun β1 β2 h => hom_ext fun q => ?_,
      fun φ => ⟨AbHom.comp φ S.retr, hom_ext fun k => ?_⟩,
      fun α => ⟨fun h => ⟨AbHom.comp α S.sect, hom_ext fun e => ?_⟩, ?_⟩⟩
    · have h1 : β1.toFun (S.π.toFun (S.sect.toFun q)) = β2.toFun (S.π.toFun (S.sect.toFun q)) :=
        congrArg (fun g : AbHom E A => g.toFun (S.sect.toFun q)) h
      rwa [S.π_sect] at h1
    · show φ.toFun (S.retr.toFun (S.ι.toFun k)) = φ.toFun k
      rw [S.retr_ι]
    · show α.toFun e = α.toFun (S.sect.toFun (S.π.toFun e))
      have hπ : S.π.toFun (E.add e (E.neg (S.sect.toFun (S.π.toFun e)))) = Q.zero := by
        rw [S.π.map_add, hom_neg, S.π_sect, g_add_right_neg]
      obtain ⟨k, hk⟩ := (S.exact_mid _).1 hπ
      have h0 : α.toFun (S.ι.toFun k) = A.zero := congrArg (fun g : AbHom K A => g.toFun k) h
      rw [hk, α.map_add, hom_neg] at h0
      exact g_eq_of_sub A h0
    · rintro ⟨β, rfl⟩
      apply hom_ext
      intro k
      show β.toFun (S.π.toFun (S.ι.toFun k)) = A.zero
      rw [(S.exact_mid _).2 ⟨k, rfl⟩, hom_zero]
  · exact ⟨lambek, lambekCo, fun d => zeroIT _ (sphere_sub d), zeroIT _ rp2_sub⟩
