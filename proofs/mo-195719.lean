import OMAStatements.S_mo_195719

open OMA.S_mo_195719

namespace OMA.P_mo_195719

variable {k : FieldK}

theorem add_zero' (M : KtMod k) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem add_neg' (M : KtMod k) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem neg_eq_of_add (M : KtMod k) {a b : M.Carrier} (h : M.add a b = M.zero) : M.neg a = b := by
  have e : M.add (M.add (M.neg a) a) b = M.add (M.neg a) (M.add a b) := M.add_assoc _ _ _
  rw [M.add_left_neg, M.zero_add, h, add_zero'] at e
  exact e.symm

theorem eq_of_sub (M : KtMod k) {x y : M.Carrier} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have e : M.add (M.add x (M.neg y)) y = M.add x (M.add (M.neg y) y) := M.add_assoc _ _ _
  rw [h, M.zero_add, M.add_left_neg, add_zero'] at e
  exact e.symm

theorem eq_zero_of_add_self (M : KtMod k) {x : M.Carrier} (h : M.add x x = x) : x = M.zero := by
  have e : M.add (M.add x x) (M.neg x) = M.add x (M.add x (M.neg x)) := M.add_assoc _ _ _
  rw [h, add_neg', add_zero'] at e
  exact e.symm

theorem add4 (M : KtMod k) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc a b (M.add c d), ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d,
    ← M.add_assoc a c (M.add b d)]

theorem map_zero' {A B : KtMod k} (f : KtHom A B) : f.toFun A.zero = B.zero := by
  apply eq_zero_of_add_self
  rw [← f.map_add, A.zero_add]

theorem map_neg' {A B : KtMod k} (f : KtHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  symm
  apply neg_eq_of_add
  rw [← f.map_add, add_neg', map_zero']

def smulHom (M : KtMod k) (c : k.Carrier) : KtHom M M where
  toFun := M.smul c
  map_add := M.smul_add c
  map_smul d x := by rw [← M.mul_smul, ← M.mul_smul, k.mul_comm]
  map_tAct x := (M.tAct_smul c x).symm

def tHom (M : KtMod k) : KtHom M M where
  toFun := M.tAct
  map_add := M.tAct_add
  map_smul := M.tAct_smul
  map_tAct _ := rfl

theorem smul_zero' (M : KtMod k) (c : k.Carrier) : M.smul c M.zero = M.zero :=
  map_zero' (smulHom M c)

theorem tAct_zero' (M : KtMod k) : M.tAct M.zero = M.zero :=
  map_zero' (tHom M)

theorem smul_neg' (M : KtMod k) (c : k.Carrier) (x : M.Carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) :=
  map_neg' (smulHom M c) x

theorem tAct_neg' (M : KtMod k) (x : M.Carrier) : M.tAct (M.neg x) = M.neg (M.tAct x) :=
  map_neg' (tHom M) x

theorem neg_zero' (M : KtMod k) : M.neg M.zero = M.zero :=
  neg_eq_of_add M (M.zero_add _)

theorem neg_add' (M : KtMod k) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply neg_eq_of_add
  rw [add4 M a b (M.neg a) (M.neg b), add_neg' M a, add_neg' M b, M.zero_add]


def mk10 (E : TwoColDoubleComplex k) (z : E.E10.Carrier) (hz : E.dv10.toFun z = E.E11.zero) :
    (EInf10 E).Carrier :=
  Quotient.mk _ (Subtype.mk z hz)

def mk01 (E : TwoColDoubleComplex k) (y : E.E01.Carrier) (hy : E.dv01.toFun y = E.E02.zero)
    (hw : ∃ w, E.dv10.toFun w = E.dh1.toFun y) : (EInf01 E).Carrier :=
  Quotient.mk _ (Subtype.mk y (And.intro hy hw))

def h1mk (E : TwoColDoubleComplex k) (y : E.E01.Carrier) (z : E.E10.Carrier)
    (hy : E.dv01.toFun y = E.E02.zero) (hz : E.dv10.toFun z = E.dh1.toFun y) : (H1Tot E).Carrier :=
  Quotient.mk _ (Subtype.mk (y, z) (And.intro hy hz))

theorem ind10 (E : TwoColDoubleComplex k) {P : (EInf10 E).Carrier → Prop}
    (h : ∀ z hz, P (mk10 E z hz)) : ∀ q, P q :=
  fun q => @Quotient.ind _ _ P (fun a => h a.1 a.2) q

theorem ind01 (E : TwoColDoubleComplex k) {P : (EInf01 E).Carrier → Prop}
    (h : ∀ y hy hw, P (mk01 E y hy hw)) : ∀ q, P q :=
  fun q => @Quotient.ind _ _ P (fun a => h a.1 (And.left a.2) (And.right a.2)) q

theorem indH1 (E : TwoColDoubleComplex k) {P : (H1Tot E).Carrier → Prop}
    (h : ∀ y z hy hz, P (h1mk E y z hy hz)) : ∀ q, P q :=
  fun q => @Quotient.ind _ _ P (fun a => h a.1.1 a.1.2 (And.left a.2) (And.right a.2)) q

def lift10 (E : TwoColDoubleComplex k) {X : Type} (f : ∀ z, E.dv10.toFun z = E.E11.zero → X)
    (hf : ∀ z1 h1 z2 h2, (∃ x, E.dv00.toFun x = E.E01.zero ∧
      E.dh0.toFun x = E.E10.add z1 (E.E10.neg z2)) → f z1 h1 = f z2 h2) :
    (EInf10 E).Carrier → X :=
  fun q => Quotient.liftOn q (fun a => f a.1 a.2) (fun a b h => hf a.1 a.2 b.1 b.2 h)

def lift01 (E : TwoColDoubleComplex k) {X : Type}
    (f : ∀ y, E.dv01.toFun y = E.E02.zero → (∃ w, E.dv10.toFun w = E.dh1.toFun y) → X)
    (hf : ∀ y1 h1 w1 y2 h2 w2, (∃ x, E.dv00.toFun x = E.E01.add y1 (E.E01.neg y2)) →
      f y1 h1 w1 = f y2 h2 w2) :
    (EInf01 E).Carrier → X :=
  fun q => Quotient.liftOn q (fun a => f a.1 (And.left a.2) (And.right a.2))
    (fun a b h => hf a.1 (And.left a.2) (And.right a.2) b.1 (And.left b.2) (And.right b.2) h)

def liftH1 (E : TwoColDoubleComplex k) {X : Type}
    (f : ∀ y z, E.dv01.toFun y = E.E02.zero → E.dv10.toFun z = E.dh1.toFun y → X)
    (hf : ∀ y1 z1 h1 g1 y2 z2 h2 g2, (∃ x, E.dv00.toFun x = E.E01.add y1 (E.E01.neg y2) ∧
      E.dh0.toFun x = E.E10.add z1 (E.E10.neg z2)) → f y1 z1 h1 g1 = f y2 z2 h2 g2) :
    (H1Tot E).Carrier → X :=
  fun q => Quotient.liftOn q (fun a => f a.1.1 a.1.2 (And.left a.2) (And.right a.2))
    (fun a b h => hf a.1.1 a.1.2 (And.left a.2) (And.right a.2)
      b.1.1 b.1.2 (And.left b.2) (And.right b.2) h)

theorem qcongr {α : Sort _} {r : α → α → Prop} {a b : α} (h : a = b) :
    Quot.mk r a = Quot.mk r b := congrArg _ h

theorem mk10_sound (E : TwoColDoubleComplex k) {z1 z2 : E.E10.Carrier} {h1 h2}
    (h : ∃ x, E.dv00.toFun x = E.E01.zero ∧ E.dh0.toFun x = E.E10.add z1 (E.E10.neg z2)) :
    mk10 E z1 h1 = mk10 E z2 h2 :=
  Quotient.sound h

theorem h1mk_sound (E : TwoColDoubleComplex k) {y1 y2 : E.E01.Carrier} {z1 z2 : E.E10.Carrier}
    {a1 b1 a2 b2}
    (h : ∃ x, E.dv00.toFun x = E.E01.add y1 (E.E01.neg y2) ∧
      E.dh0.toFun x = E.E10.add z1 (E.E10.neg z2)) :
    h1mk E y1 z1 a1 b1 = h1mk E y2 z2 a2 b2 :=
  Quotient.sound h

theorem h1mk_exact (E : TwoColDoubleComplex k) {y1 y2 : E.E01.Carrier} {z1 z2 : E.E10.Carrier}
    {a1 b1 a2 b2} (h : h1mk E y1 z1 a1 b1 = h1mk E y2 z2 a2 b2) :
    ∃ x, E.dv00.toFun x = E.E01.add y1 (E.E01.neg y2) ∧
      E.dh0.toFun x = E.E10.add z1 (E.E10.neg z2) :=
  Quotient.exact h

theorem mk01_exact (E : TwoColDoubleComplex k) {y1 y2 : E.E01.Carrier} {a1 b1 a2 b2}
    (h : mk01 E y1 a1 b1 = mk01 E y2 a2 b2) :
    ∃ x, E.dv00.toFun x = E.E01.add y1 (E.E01.neg y2) :=
  Quotient.exact h


theorem part1 (E : TwoColDoubleComplex k) :
    ∃ (i : KtHom (EInf10 E) (H1Tot E)) (p : KtHom (H1Tot E) (EInf01 E)), IsShortExact i p := by
  let i : KtHom (EInf10 E) (H1Tot E) :=
    { toFun := lift10 E (fun z hz => h1mk E E.E01.zero z (map_zero' E.dv01)
          (hz.trans (map_zero' E.dh1).symm))
        (fun z1 h1 z2 h2 hx => by
          obtain ⟨x, hx, ex⟩ := hx
          apply h1mk_sound
          refine ⟨x, ?_, ex⟩
          rw [hx, neg_zero', E.E01.zero_add])
      map_add := by
        refine ind10 E (fun z1 h1 => ?_)
        refine ind10 E (fun z2 h2 => ?_)
        exact qcongr (Subtype.ext (Prod.ext (by exact (E.E01.zero_add _).symm) (by rfl)))
      map_smul := fun c => by
        refine ind10 E (fun z1 h1 => ?_)
        exact qcongr (Subtype.ext (Prod.ext (by exact (smul_zero' _ c).symm) (by rfl)))
      map_tAct := by
        refine ind10 E (fun z1 h1 => ?_)
        exact qcongr (Subtype.ext (Prod.ext (by exact (tAct_zero' _).symm) (by rfl))) }
  let p : KtHom (H1Tot E) (EInf01 E) :=
    { toFun := liftH1 E (fun y z hy hz => mk01 E y hy ⟨z, hz⟩)
        (fun y1 z1 h1 g1 y2 z2 h2 g2 hx => by
          obtain ⟨x, hx, _⟩ := hx
          exact Quotient.sound ⟨x, hx⟩)
      map_add := by
        refine indH1 E (fun y1 z1 a1 b1 => ?_)
        refine indH1 E (fun y2 z2 a2 b2 => ?_)
        rfl
      map_smul := fun c => by
        refine indH1 E (fun y1 z1 a1 b1 => ?_)
        rfl
      map_tAct := by
        refine indH1 E (fun y1 z1 a1 b1 => ?_)
        rfl }
  refine ⟨i, p, ?_, ?_, ?_⟩
  · refine ind10 E (fun z1 h1 => ?_)
    refine ind10 E (fun z2 h2 => ?_)
    intro h
    have h' : ∃ x, E.dv00.toFun x = E.E01.add E.E01.zero (E.E01.neg E.E01.zero) ∧
        E.dh0.toFun x = E.E10.add z1 (E.E10.neg z2) := Quotient.exact h
    obtain ⟨x, hx, ex⟩ := h'
    apply mk10_sound
    refine ⟨x, ?_, ex⟩
    rw [hx, neg_zero', E.E01.zero_add]
  · refine ind01 E (fun y hy hw => ?_)
    obtain ⟨w, hw'⟩ := hw
    exact ⟨h1mk E y w hy hw', rfl⟩
  · intro q0
    constructor
    · revert q0
      refine indH1 E (fun y z hy hz => ?_)
      intro h
      have h' : ∃ x, E.dv00.toFun x = E.E01.add y (E.E01.neg E.E01.zero) := Quotient.exact h
      obtain ⟨x, hx⟩ := h'
      rw [neg_zero', add_zero'] at hx
      have hx' : E.dv00.toFun x = y := hx
      have hw : E.dv10.toFun (E.E10.add z (E.E10.neg (E.dh0.toFun x))) = E.E11.zero := by
        rw [E.dv10.map_add, map_neg', hz, ← E.comm0, hx', add_neg']
      have ha : E.dv00.toFun (E.E00.neg x) = E.E01.add E.E01.zero (E.E01.neg y) := by
        rw [map_neg', hx', E.E01.zero_add]
      have hb : E.dh0.toFun (E.E00.neg x) =
          E.E10.add (E.E10.add z (E.E10.neg (E.dh0.toFun x))) (E.E10.neg z) := by
        rw [map_neg', E.E10.add_comm z, E.E10.add_assoc, add_neg', add_zero']
      refine ⟨mk10 E _ hw, ?_⟩
      show h1mk E E.E01.zero (E.E10.add z (E.E10.neg (E.dh0.toFun x))) (map_zero' E.dv01)
        (hw.trans (map_zero' E.dh1).symm) = h1mk E y z hy hz
      exact h1mk_sound E ⟨E.E00.neg x, ha, hb⟩
    · rintro ⟨q, rfl⟩
      revert q
      refine ind10 E (fun z1 h1 => ?_)
      rfl


theorem part2a {A B C : KtMod k} (i : KtHom A B) (p : KtHom B C) (hex : IsShortExact i p)
    (s : KtHom C B) (hs : ∀ c, p.toFun (s.toFun c) = c) : Nonempty (KtIso B (DirectSum A C)) := by
  obtain ⟨hinj, -, hker⟩ := hex
  have hpi : ∀ a, p.toFun (i.toFun a) = C.zero := fun a => (hker _).2 ⟨a, rfl⟩
  have hex' : ∀ b, ∃ a, i.toFun a = B.add b (B.neg (s.toFun (p.toFun b))) := fun b =>
    (hker _).1 (by rw [p.map_add, map_neg', hs, add_neg'])
  obtain ⟨r, hr⟩ : ∃ r : B.Carrier → A.Carrier,
      ∀ b, i.toFun (r b) = B.add b (B.neg (s.toFun (p.toFun b))) :=
    ⟨fun b => Classical.choose (hex' b), fun b => Classical.choose_spec (hex' b)⟩
  refine ⟨{ toHom := { toFun := fun b => (r b, p.toFun b), map_add := ?_, map_smul := ?_,
                       map_tAct := ?_ },
            invHom := { toFun := fun q => B.add (i.toFun q.1) (s.toFun q.2), map_add := ?_,
                        map_smul := ?_, map_tAct := ?_ },
            left_inv := ?_, right_inv := ?_ }⟩
  · intro b1 b2
    apply Prod.ext
    · show r (B.add b1 b2) = A.add (r b1) (r b2)
      apply hinj
      rw [hr, i.map_add, hr, hr, p.map_add, s.map_add, neg_add', add4]
    · exact p.map_add b1 b2
  · intro c b
    apply Prod.ext
    · show r (B.smul c b) = A.smul c (r b)
      apply hinj
      rw [hr, i.map_smul, hr, p.map_smul, s.map_smul, B.smul_add, smul_neg']
    · exact p.map_smul c b
  · intro b
    apply Prod.ext
    · show r (B.tAct b) = A.tAct (r b)
      apply hinj
      rw [hr, i.map_tAct, hr, p.map_tAct, s.map_tAct, B.tAct_add, tAct_neg']
    · exact p.map_tAct b
  · intro q1 q2
    show B.add (i.toFun (A.add q1.1 q2.1)) (s.toFun (C.add q1.2 q2.2)) =
      B.add (B.add (i.toFun q1.1) (s.toFun q1.2)) (B.add (i.toFun q2.1) (s.toFun q2.2))
    rw [i.map_add, s.map_add, add4]
  · intro c q
    show B.add (i.toFun (A.smul c q.1)) (s.toFun (C.smul c q.2)) =
      B.smul c (B.add (i.toFun q.1) (s.toFun q.2))
    rw [i.map_smul, s.map_smul, B.smul_add]
  · intro q
    show B.add (i.toFun (A.tAct q.1)) (s.toFun (C.tAct q.2)) =
      B.tAct (B.add (i.toFun q.1) (s.toFun q.2))
    rw [i.map_tAct, s.map_tAct, B.tAct_add]
  · intro b
    show B.add (i.toFun (r b)) (s.toFun (p.toFun b)) = b
    rw [hr, B.add_assoc, B.add_left_neg, add_zero']
  · intro q
    apply Prod.ext
    · show r (B.add (i.toFun q.1) (s.toFun q.2)) = q.1
      apply hinj
      rw [hr, p.map_add, hpi, hs, C.zero_add, B.add_assoc, add_neg', add_zero']
    · show p.toFun (B.add (i.toFun q.1) (s.toFun q.2)) = q.2
      rw [p.map_add, hpi, hs, C.zero_add]

theorem tPow_hom {A B : KtMod k} (f : KtHom A B) (n : Nat) (a : A.Carrier) :
    f.toFun (tPow A n a) = tPow B n (f.toFun a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f.toFun (A.tAct (tPow A n a)) = B.tAct (tPow B n (f.toFun a))
    rw [f.map_tAct, ih]

theorem tPow_add' (M : KtMod k) (m n : Nat) (x : M.Carrier) :
    tPow M (m + n) x = tPow M n (tPow M m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show M.tAct (tPow M (m + n) x) = M.tAct (tPow M n (tPow M m x))
    rw [ih]

theorem part2b {A B C : KtMod k} (i : KtHom A B) (p : KtHom B C) (hex : IsShortExact i p) :
    ∀ m n : Nat, (∀ a, tPow A m a = A.zero) → (∀ c, tPow C n c = C.zero) →
      ∀ b, tPow B (m + n) b = B.zero := by
  intro m n hA hC b
  obtain ⟨-, -, hker⟩ := hex
  have h1 : p.toFun (tPow B n b) = C.zero := by rw [tPow_hom, hC]
  obtain ⟨a, ha⟩ := (hker _).1 h1
  rw [Nat.add_comm, tPow_add', ← ha, ← tPow_hom, hA, map_zero']


def ZeroM (k : FieldK) : KtMod k where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  tAct _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  tAct_add _ _ := rfl
  tAct_smul _ _ := rfl

def zHom (A B : KtMod k) : KtHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm
  map_smul c _ := (smul_zero' B c).symm
  map_tAct _ := (tAct_zero' B).symm

def idHom (A : KtMod k) : KtHom A A where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_tAct _ := rfl

def fstHom (k : FieldK) : KtHom (ModKt2 k) (ModKt1 k) where
  toFun p := p.1
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_tAct _ := rfl

def Es (k : FieldK) : TwoColDoubleComplex k where
  E00 := ZeroM k
  E01 := ModKt1 k
  E02 := ZeroM k
  E10 := ModKt1 k
  E11 := ZeroM k
  E12 := ZeroM k
  dv00 := zHom _ _
  dv01 := zHom _ _
  dv10 := zHom _ _
  dv11 := zHom _ _
  dh0 := zHom _ _
  dh1 := zHom _ _
  dh2 := zHom _ _
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := rfl
  comm1 _ := rfl

def Ee (k : FieldK) : TwoColDoubleComplex k where
  E00 := ZeroM k
  E01 := ModKt1 k
  E02 := ZeroM k
  E10 := ModKt2 k
  E11 := ModKt1 k
  E12 := ZeroM k
  dv00 := zHom _ _
  dv01 := zHom _ _
  dv10 := fstHom k
  dv11 := zHom _ _
  dh0 := zHom _ _
  dh1 := idHom _
  dh2 := zHom _ _
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := rfl
  comm1 _ := rfl

def iso10s (k : FieldK) : KtIso (EInf10 (Es k)) (ModKt1 k) where
  toHom :=
    { toFun := lift10 (Es k) (fun z _ => z) (fun z1 _ z2 _ hx => by
        obtain ⟨x, _, ex⟩ := hx
        exact eq_of_sub (ModKt1 k) ex.symm)
      map_add := by
        refine ind10 _ (fun z1 h1 => ?_)
        refine ind10 _ (fun z2 h2 => ?_)
        rfl
      map_smul := fun c => by
        refine ind10 _ (fun z1 h1 => ?_)
        rfl
      map_tAct := by
        refine ind10 _ (fun z1 h1 => ?_)
        rfl }
  invHom :=
    { toFun := fun z => mk10 (Es k) z rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := by
    refine ind10 _ (fun z1 h1 => ?_)
    rfl
  right_inv := fun _ => rfl

def iso01s (k : FieldK) : KtIso (EInf01 (Es k)) (ModKt1 k) where
  toHom :=
    { toFun := lift01 (Es k) (fun y _ _ => y) (fun y1 _ _ y2 _ _ hx => by
        obtain ⟨x, ex⟩ := hx
        exact eq_of_sub (ModKt1 k) ex.symm)
      map_add := by
        refine ind01 _ (fun y1 a1 b1 => ?_)
        refine ind01 _ (fun y2 a2 b2 => ?_)
        rfl
      map_smul := fun c => by
        refine ind01 _ (fun y1 a1 b1 => ?_)
        rfl
      map_tAct := by
        refine ind01 _ (fun y1 a1 b1 => ?_)
        rfl }
  invHom :=
    { toFun := fun y => mk01 (Es k) y rfl ⟨y, rfl⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := by
    refine ind01 _ (fun y1 a1 b1 => ?_)
    rfl
  right_inv := fun _ => rfl

def isoH1s (k : FieldK) : KtIso (H1Tot (Es k)) (DirectSum (ModKt1 k) (ModKt1 k)) where
  toHom :=
    { toFun := liftH1 (Es k) (fun y z _ _ => ((y, z) : k.Carrier × k.Carrier))
        (fun y1 z1 _ _ y2 z2 _ _ hx => by
          obtain ⟨x, ex1, ex2⟩ := hx
          obtain rfl := eq_of_sub (ModKt1 k) ex1.symm
          obtain rfl := eq_of_sub (ModKt1 k) ex2.symm
          rfl)
      map_add := by
        refine indH1 _ (fun y1 z1 a1 b1 => ?_)
        refine indH1 _ (fun y2 z2 a2 b2 => ?_)
        rfl
      map_smul := fun c => by
        refine indH1 _ (fun y1 z1 a1 b1 => ?_)
        rfl
      map_tAct := by
        refine indH1 _ (fun y1 z1 a1 b1 => ?_)
        rfl }
  invHom :=
    { toFun := fun q => h1mk (Es k) q.1 q.2 rfl rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := by
    refine indH1 _ (fun y1 z1 a1 b1 => ?_)
    rfl
  right_inv := fun _ => rfl

def iso10e (k : FieldK) : KtIso (EInf10 (Ee k)) (ModKt1 k) where
  toHom :=
    { toFun := lift10 (Ee k) (fun z _ => (z : k.Carrier × k.Carrier).2) (fun z1 _ z2 _ hx => by
        obtain ⟨x, _, ex⟩ := hx
        exact congrArg Prod.snd (eq_of_sub (ModKt2 k) ex.symm))
      map_add := by
        refine ind10 _ (fun z1 h1 => ?_)
        refine ind10 _ (fun z2 h2 => ?_)
        rfl
      map_smul := fun c => by
        refine ind10 _ (fun z1 h1 => ?_)
        rfl
      map_tAct := by
        refine ind10 _ (fun z1 h1 => ?_)
        exact h1 }
  invHom :=
    { toFun := fun b => mk10 (Ee k) ((k.zero, b) : k.Carrier × k.Carrier) rfl
      map_add := fun b1 b2 => qcongr (Subtype.ext (by exact Prod.ext (k.zero_add k.zero).symm rfl))
      map_smul := fun c b => qcongr (Subtype.ext (by exact Prod.ext (smul_zero' (ModKt1 k) c).symm rfl))
      map_tAct := fun _ => rfl }
  left_inv := by
    refine ind10 _ (fun z1 h1 => ?_)
    exact qcongr (Subtype.ext (by exact Prod.ext h1.symm rfl))
  right_inv := fun _ => rfl

def iso01e (k : FieldK) : KtIso (EInf01 (Ee k)) (ModKt1 k) where
  toHom :=
    { toFun := lift01 (Ee k) (fun y _ _ => y) (fun y1 _ _ y2 _ _ hx => by
        obtain ⟨x, ex⟩ := hx
        exact eq_of_sub (ModKt1 k) ex.symm)
      map_add := by
        refine ind01 _ (fun y1 a1 b1 => ?_)
        refine ind01 _ (fun y2 a2 b2 => ?_)
        rfl
      map_smul := fun c => by
        refine ind01 _ (fun y1 a1 b1 => ?_)
        rfl
      map_tAct := by
        refine ind01 _ (fun y1 a1 b1 => ?_)
        rfl }
  invHom :=
    { toFun := fun y => mk01 (Ee k) y rfl ⟨((y, k.zero) : k.Carrier × k.Carrier), rfl⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := by
    refine ind01 _ (fun y1 a1 b1 => ?_)
    rfl
  right_inv := fun _ => rfl

def isoH1e (k : FieldK) : KtIso (H1Tot (Ee k)) (ModKt2 k) where
  toHom :=
    { toFun := liftH1 (Ee k) (fun _ z _ _ => z) (fun y1 z1 _ _ y2 z2 _ _ hx => by
        obtain ⟨x, _, ex⟩ := hx
        exact eq_of_sub (ModKt2 k) ex.symm)
      map_add := by
        refine indH1 _ (fun y1 z1 a1 b1 => ?_)
        refine indH1 _ (fun y2 z2 a2 b2 => ?_)
        rfl
      map_smul := fun c => by
        refine indH1 _ (fun y1 z1 a1 b1 => ?_)
        rfl
      map_tAct := by
        refine indH1 _ (fun y1 z1 a1 b1 => ?_)
        rfl }
  invHom :=
    { toFun := fun z => h1mk (Ee k) (z : k.Carrier × k.Carrier).1 z rfl rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := by
    refine indH1 _ (fun y1 z1 a1 b1 => ?_)
    exact qcongr (Subtype.ext (Prod.ext (by exact b1) (by rfl)))
  right_inv := fun _ => rfl

theorem tsplit (k : FieldK) : ∀ q, (H1Tot (Es k)).tAct q = (H1Tot (Es k)).zero := by
  refine indH1 _ (fun y1 z1 a1 b1 => ?_)
  rfl

theorem noniso (k : FieldK) : ¬ Nonempty (KtIso (H1Tot (Ee k)) (H1Tot (Es k))) := by
  rintro ⟨e⟩
  let u : (H1Tot (Ee k)).Carrier :=
    h1mk (Ee k) k.one ((k.one, k.zero) : k.Carrier × k.Carrier) rfl rfl
  have h2 : e.toHom.toFun ((H1Tot (Ee k)).tAct u) = e.toHom.toFun (H1Tot (Ee k)).zero := by
    rw [e.toHom.map_tAct, tsplit, map_zero']
  have h3 := congrArg e.invHom.toFun h2
  rw [e.left_inv, e.left_inv] at h3
  have h4 : ((k.zero, k.one) : k.Carrier × k.Carrier) = (k.zero, k.zero) :=
    congrArg (isoH1e k).toHom.toFun h3
  exact k.one_ne_zero (congrArg Prod.snd h4)

end OMA.P_mo_195719

theorem OMA.solution : type_of% @OMA.S_mo_195719.main := by
  intro k
  refine ⟨fun E => OMA.P_mo_195719.part1 E, fun A B C i p hex =>
    ⟨fun s hs => OMA.P_mo_195719.part2a i p hex s hs, OMA.P_mo_195719.part2b i p hex⟩,
    OMA.P_mo_195719.Ee k, OMA.P_mo_195719.Es k, ⟨OMA.P_mo_195719.iso10e k⟩,
    ⟨OMA.P_mo_195719.iso01e k⟩, ⟨OMA.P_mo_195719.iso10s k⟩, ⟨OMA.P_mo_195719.iso01s k⟩,
    ⟨OMA.P_mo_195719.isoH1e k⟩, ⟨OMA.P_mo_195719.isoH1s k⟩, OMA.P_mo_195719.noniso k⟩
