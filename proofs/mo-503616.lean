import OMAStatements.S_mo_503616

open OMA.S_mo_503616

namespace OMA.P_mo_503616

/-! ### Part 1: Basic CRing, FieldData, Hom, Ideal, PrimeIdeal lemmas -/

lemma cring_add_zero (A : CRing) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma cring_add_right_neg (A : CRing) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma cring_zero_mul (A : CRing) (a : A.carrier) : A.mul A.zero a = A.zero := by
  have h1 : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [A.mul_comm A.zero a, ← A.left_distrib, A.zero_add]
  have h2 := congrArg (A.add (A.neg (A.mul A.zero a))) h1
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

lemma cring_mul_zero (A : CRing) (a : A.carrier) : A.mul a A.zero = A.zero := by
  rw [A.mul_comm, cring_zero_mul]

lemma cring_mul_one (A : CRing) (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

lemma cring_right_distrib (A : CRing) (a b c : A.carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

lemma cring_mul_neg (A : CRing) (a b : A.carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  have h : A.add (A.mul a b) (A.mul a (A.neg b)) = A.zero := by
    rw [← A.left_distrib, cring_add_right_neg, cring_mul_zero]
  have h2 := congrArg (A.add (A.neg (A.mul a b))) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, cring_add_zero] at h2
  exact h2

lemma cring_neg_mul (A : CRing) (a b : A.carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, cring_mul_neg, A.mul_comm]

lemma cring_neg_neg (A : CRing) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (A.add a) (A.add_left_neg (A.neg a))
  rw [cring_add_zero, ← A.add_assoc, A.add_comm a (A.neg (A.neg a)),
      A.add_assoc, cring_add_right_neg, cring_add_zero] at h
  exact h

lemma cring_neg_zero (A : CRing) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [cring_add_zero] at h
  exact h

lemma cring_neg_add (A : CRing) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc, A.add_comm b (A.add (A.neg a) (A.neg b)),
        A.add_assoc (A.neg a), A.add_left_neg b, cring_add_zero, cring_add_right_neg]
  have h2 := congrArg (A.add (A.neg (A.add a b))) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, cring_add_zero] at h2
  exact h2.symm

lemma cring_sub_eq_zero_iff (A : CRing) (a b : A.carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun x => A.add x b) h
    rw [A.zero_add, A.add_assoc, A.add_left_neg, cring_add_zero] at h2
    exact h2
  · intro h
    rw [h, cring_add_right_neg]

lemma hom_map_zero {A B : CRing} (f : CRingHom A B) : f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2

lemma hom_map_neg {A B : CRing} (f : CRingHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, cring_add_right_neg, hom_map_zero]
  have h2 := congrArg (B.add (B.neg (f.toFun a))) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add, cring_add_zero] at h2
  exact h2

lemma hom_map_pow {A B : CRing} (f : CRingHom A B) (a : A.carrier) (n : Nat) :
    f.toFun (ringPow A a n) = ringPow B (f.toFun a) n := by
  induction n with
  | zero => exact f.map_one
  | succ k ih =>
    show f.toFun (A.mul (ringPow A a k) a) = B.mul (ringPow B (f.toFun a) k) (f.toFun a)
    rw [f.map_mul, ih]

lemma hom_map_natCast {A B : CRing} (f : CRingHom A B) (n : Nat) :
    f.toFun (ringNatCast A n) = ringNatCast B n := by
  induction n with
  | zero => exact hom_map_zero f
  | succ k ih =>
    show f.toFun (A.add (ringNatCast A k) A.one) = B.add (ringNatCast B k) B.one
    rw [f.map_add, ih, f.map_one]

lemma ringPow_add (A : CRing) (a : A.carrier) (m n : Nat) :
    ringPow A a (m + n) = A.mul (ringPow A a m) (ringPow A a n) := by
  induction n with
  | zero =>
    show ringPow A a m = A.mul (ringPow A a m) A.one
    rw [cring_mul_one]
  | succ k ih =>
    show A.mul (ringPow A a (m + k)) a = A.mul (ringPow A a m) (A.mul (ringPow A a k) a)
    rw [ih, A.mul_assoc]

lemma ringPow_zero_base (A : CRing) (n : Nat) (hn : 0 < n) : ringPow A A.zero n = A.zero := by
  cases n with
  | zero => omega
  | succ k =>
    show A.mul (ringPow A A.zero k) A.zero = A.zero
    rw [cring_mul_zero]

lemma ringNatCast_add (A : CRing) (m n : Nat) :
    ringNatCast A (m + n) = A.add (ringNatCast A m) (ringNatCast A n) := by
  induction n with
  | zero =>
    show ringNatCast A m = A.add (ringNatCast A m) A.zero
    rw [cring_add_zero]
  | succ k ih =>
    show A.add (ringNatCast A (m + k)) A.one = A.add (ringNatCast A m) (A.add (ringNatCast A k) A.one)
    rw [ih, A.add_assoc]

lemma ringNatCast_mul (A : CRing) (m n : Nat) :
    ringNatCast A (m * n) = A.mul (ringNatCast A m) (ringNatCast A n) := by
  induction n with
  | zero =>
    show ringNatCast A 0 = A.mul (ringNatCast A m) A.zero
    rw [cring_mul_zero]
    rfl
  | succ k ih =>
    have hmul : m * (k + 1) = m * k + m := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, ringNatCast_add, ih]
    show A.add (A.mul (ringNatCast A m) (ringNatCast A k)) (ringNatCast A m) =
         A.mul (ringNatCast A m) (A.add (ringNatCast A k) A.one)
    rw [A.left_distrib, cring_mul_one]

lemma ideal_neg_mem {A : CRing} (I : Ideal A) {a : A.carrier} (ha : I.mem a) :
    I.mem (A.neg a) := by
  have h : A.neg a = A.mul (A.neg A.one) a := by
    rw [cring_neg_mul, A.one_mul]
  rw [h]
  exact I.mul_mem_left (A.neg A.one) ha

lemma ideal_sub_mem {A : CRing} (I : Ideal A) {a b : A.carrier} (ha : I.mem a) (hb : I.mem b) :
    I.mem (A.add a (A.neg b)) :=
  I.add_mem ha (ideal_neg_mem I hb)

lemma ideal_ext {A : CRing} {I J : Ideal A} (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  cases I with
  | mk mem1 z1 a1 m1 =>
    cases J with
    | mk mem2 z2 a2 m2 =>
      have hmem : mem1 = mem2 := funext fun x => propext (h x)
      subst hmem
      rfl

lemma primeIdeal_ext {A : CRing} {p q : PrimeIdeal A}
    (h : ∀ a, p.toIdeal.mem a ↔ q.toIdeal.mem a) : p = q := by
  cases p with
  | mk I1 o1 m1 =>
    cases q with
    | mk I2 o2 m2 =>
      have hI : I1 = I2 := ideal_ext h
      subst hI
      rfl

lemma primeIdeal_pow_mem {A : CRing} (p : PrimeIdeal A) {a : A.carrier} (n : Nat)
    (h : p.toIdeal.mem (ringPow A a n)) : p.toIdeal.mem a := by
  induction n with
  | zero =>
    exact False.elim (p.one_not_mem h)
  | succ k ih =>
    have hm : p.toIdeal.mem (A.mul (ringPow A a k) a) := h
    cases p.mul_mem_or (ringPow A a k) a hm with
    | inl h1 => exact ih h1
    | inr h2 => exact h2

def IsIntegralDomain (A : CRing) : Prop :=
  A.one ≠ A.zero ∧ ∀ a b : A.carrier, A.mul a b = A.zero → a = A.zero ∨ b = A.zero

lemma field_isIntegralDomain (F : FieldData) : IsIntegralDomain F.toCRing := by
  refine ⟨F.one_ne_zero, ?_⟩
  intro a b hab
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) hab
    rw [cring_mul_zero, ← F.mul_assoc, F.mul_comm (F.inv a) a,
        F.mul_inv_cancel a ha, F.one_mul] at h1
    exact h1

def zeroIdeal (A : CRing) : Ideal A where
  mem a := a = A.zero
  zero_mem := rfl
  add_mem {a b} ha hb := by rw [ha, hb, A.zero_add]
  mul_mem_left c {b} hb := by rw [hb, cring_mul_zero]

def zeroPrimeIdeal (A : CRing) (hdom : IsIntegralDomain A) : PrimeIdeal A where
  toIdeal := zeroIdeal A
  one_not_mem := hdom.1
  mul_mem_or a b hab := hdom.2 a b hab

lemma specMap_mono {A B : CRing} (f : CRingHom A B) {q1 q2 : PrimeIdeal B}
    (h : ∀ b, q1.toIdeal.mem b → q2.toIdeal.mem b) :
    ∀ a, (specMap f q1).toIdeal.mem a → (specMap f q2).toIdeal.mem a :=
  fun a ha => h (f.toFun a) ha

/-! ### Part 2: Pillar 1 (Scheme Image & Nil-Ideal Reduction Homeomorphism) -/

def liftPrimeQuot (A : CRing) (I : Ideal A) (p : PrimeIdeal A)
    (hIp : ∀ a, I.mem a → p.toIdeal.mem a) : PrimeIdeal (QuotRing A I) where
  toIdeal := {
    mem := Quot.lift p.toIdeal.mem (fun a b hab => by
      apply propext
      constructor
      · intro ha
        have hsub : p.toIdeal.mem (A.add a (A.neg b)) := hIp _ hab
        have hadd : p.toIdeal.mem (A.add a (A.neg (A.add a (A.neg b)))) :=
          ideal_sub_mem p.toIdeal ha hsub
        rw [cring_neg_add, cring_neg_neg, ← A.add_assoc a (A.neg a),
            cring_add_right_neg, A.zero_add] at hadd
        exact hadd
      · intro hb
        have hsub : p.toIdeal.mem (A.add a (A.neg b)) := hIp _ hab
        have hadd : p.toIdeal.mem (A.add (A.add a (A.neg b)) b) :=
          p.toIdeal.add_mem hsub hb
        rw [A.add_assoc, A.add_left_neg, cring_add_zero] at hadd
        exact hadd)
    zero_mem := p.toIdeal.zero_mem
    add_mem := fun {x y} hx hy => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact p.toIdeal.add_mem hx hy
    mul_mem_left := fun x {y} hy => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact p.toIdeal.mul_mem_left a hy
  }
  one_not_mem := p.one_not_mem
  mul_mem_or := fun x y hxy => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact p.mul_mem_or a b hxy

lemma quotMkHom_surj (A : CRing) (I : Ideal A) (x : (QuotRing A I).carrier) :
    ∃ a : A.carrier, (quotMkHom A I).toFun a = x := by
  induction x using Quot.ind with | _ a =>
  exact ⟨a, rfl⟩

lemma specMap_surj_inj {A B : CRing} (f : CRingHom A B)
    (hf : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b)
    (q1 q2 : PrimeIdeal B) (h : specMap f q1 = specMap f q2) : q1 = q2 := by
  apply primeIdeal_ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  have ha : (specMap f q1).toIdeal.mem a ↔ (specMap f q2).toIdeal.mem a := by
    rw [h]
  exact ha

lemma specMap_surj_reflects_sub {A B : CRing} (f : CRingHom A B)
    (hf : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b)
    {q1 q2 : PrimeIdeal B}
    (h : ∀ a, (specMap f q1).toIdeal.mem a → (specMap f q2).toIdeal.mem a) :
    ∀ b, q1.toIdeal.mem b → q2.toIdeal.mem b := by
  intro b hb
  obtain ⟨a, rfl⟩ := hf b
  exact h a hb

lemma specMap_surj_strictSub {A B : CRing} (f : CRingHom A B)
    (hf : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b)
    {q1 q2 : PrimeIdeal B} :
    primeStrictSub (specMap f q1) (specMap f q2) ↔ primeStrictSub q1 q2 := by
  constructor
  · rintro ⟨hsub, ⟨a, ha2, ha1⟩⟩
    exact ⟨specMap_surj_reflects_sub f hf hsub, ⟨f.toFun a, ha2, ha1⟩⟩
  · rintro ⟨hsub, ⟨b, hb2, hb1⟩⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨specMap_mono f hsub, ⟨a, hb2, hb1⟩⟩

def quotPullbackIdeal {A B : CRing} (f : CRingHom A B) (J : Ideal B) : Ideal A where
  mem a := J.mem (f.toFun a)
  zero_mem := by rw [hom_map_zero]; exact J.zero_mem
  add_mem {a b} ha hb := by rw [f.map_add]; exact J.add_mem ha hb
  mul_mem_left c {b} hb := by rw [f.map_mul]; exact J.mul_mem_left (f.toFun c) hb

def quotImageIdeal (A : CRing) (I J : Ideal A) : Ideal (QuotRing A I) where
  mem x := ∃ a : A.carrier, Quot.mk (idealRel A I) a = x ∧ J.mem a
  zero_mem := ⟨A.zero, rfl, J.zero_mem⟩
  add_mem := fun ⟨a1, h1, ha1⟩ ⟨a2, h2, ha2⟩ =>
    ⟨A.add a1 a2, by rw [← h1, ← h2]; rfl, J.add_mem ha1 ha2⟩
  mul_mem_left x := fun ⟨b, hb, hJb⟩ => by
    induction x using Quot.ind with | _ a =>
    exact ⟨A.mul a b, by rw [← hb]; rfl, J.mul_mem_left a hJb⟩

lemma pillar1 : Pillar1SchemeImageAndReduction := by
  constructor
  · intro A B f p ⟨q, hq⟩ a ha
    rw [← hq]
    show q.toIdeal.mem (f.toFun a)
    have hfa : f.toFun a = B.zero := ha
    rw [hfa]
    exact q.toIdeal.zero_mem
  · intro A I hnil
    have hsub_nil : ∀ p : PrimeIdeal A, ∀ a, I.mem a → p.toIdeal.mem a := by
      intro p a ha
      obtain ⟨n, hn⟩ := hnil a ha
      apply primeIdeal_pow_mem p n
      rw [hn]
      exact p.toIdeal.zero_mem
    have hbij_surj : ∀ p : PrimeIdeal A,
        ∃ q : PrimeIdeal (QuotRing A I), specMap (quotMkHom A I) q = p := by
      intro p
      refine ⟨liftPrimeQuot A I p (hsub_nil p), ?_⟩
      apply primeIdeal_ext
      intro a
      rfl
    have hbij_inj : ∀ q1 q2 : PrimeIdeal (QuotRing A I),
        specMap (quotMkHom A I) q1 = specMap (quotMkHom A I) q2 → q1 = q2 :=
      specMap_surj_inj (quotMkHom A I) (quotMkHom_surj A I)
    refine ⟨hbij_inj, hbij_surj, ?_, ?_⟩
    · intro S
      constructor
      · rintro ⟨J, hJ⟩
        refine ⟨quotImageIdeal A I J, ?_⟩
        intro q
        dsimp only
        rw [hJ (specMap (quotMkHom A I) q)]
        constructor
        · intro hV x ⟨a, hxa, hJa⟩
          rw [← hxa]
          exact hV a hJa
        · intro hV a hJa
          exact hV (Quot.mk _ a) ⟨a, rfl, hJa⟩
      · rintro ⟨J', hJ'⟩
        refine ⟨quotPullbackIdeal (quotMkHom A I) J', ?_⟩
        intro p
        obtain ⟨q, rfl⟩ := hbij_surj p
        have hq' := hJ' q
        dsimp only at hq'
        rw [hq']
        constructor
        · intro hV a ha
          exact hV (Quot.mk _ a) ha
        · intro hV x hx
          induction x using Quot.ind with | _ a =>
          exact hV a hx
    · intro d
      have hdim_atleast : ∀ k : Nat,
          hasKrullDimAtLeast (QuotRing A I) k ↔ hasKrullDimAtLeast A k := by
        intro k
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨fun i => specMap (quotMkHom A I) (c i), ?_⟩
          intro i j hij
          exact (specMap_surj_strictSub (quotMkHom A I) (quotMkHom_surj A I)).mpr (hc i j hij)
        · rintro ⟨c, hc⟩
          let q : PrimeIdeal A → PrimeIdeal (QuotRing A I) := fun p => Classical.choose (hbij_surj p)
          have hq : ∀ p, specMap (quotMkHom A I) (q p) = p := fun p => Classical.choose_spec (hbij_surj p)
          refine ⟨fun i => q (c i), ?_⟩
          intro i j hij
          rw [← (specMap_surj_strictSub (quotMkHom A I) (quotMkHom_surj A I))]
          rw [hq (c i), hq (c j)]
          exact hc i j hij
      constructor
      · rintro ⟨hd, hnd⟩
        exact ⟨(hdim_atleast d).mp hd, fun h => hnd ((hdim_atleast (d + 1)).mpr h)⟩
      · rintro ⟨hd, hnd⟩
        exact ⟨(hdim_atleast d).mpr hd, fun h => hnd ((hdim_atleast (d + 1)).mp h)⟩

/-! ### Part 3: Ring Isomorphisms from Surjective Homomorphisms & Dimension Invariance -/

structure CRingIso (A B : CRing) where
  toHom : CRingHom A B
  invHom : CRingHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

lemma iso_preserves_krullDimAtLeast {A B : CRing} (e : CRingIso A B) (d : Nat) :
    hasKrullDimAtLeast A d ↔ hasKrullDimAtLeast B d := by
  have hstrict_to : ∀ q1 q2 : PrimeIdeal B,
      primeStrictSub q1 q2 → primeStrictSub (specMap e.toHom q1) (specMap e.toHom q2) := by
    intro q1 q2 ⟨hsub, ⟨b, hb2, hb1⟩⟩
    refine ⟨specMap_mono e.toHom hsub, ⟨e.invHom.toFun b, ?_, ?_⟩⟩
    · show q2.toIdeal.mem (e.toHom.toFun (e.invHom.toFun b))
      rw [e.right_inv]
      exact hb2
    · show ¬ q1.toIdeal.mem (e.toHom.toFun (e.invHom.toFun b))
      rw [e.right_inv]
      exact hb1
  have hstrict_inv : ∀ p1 p2 : PrimeIdeal A,
      primeStrictSub p1 p2 → primeStrictSub (specMap e.invHom p1) (specMap e.invHom p2) := by
    intro p1 p2 ⟨hsub, ⟨a, ha2, ha1⟩⟩
    refine ⟨specMap_mono e.invHom hsub, ⟨e.toHom.toFun a, ?_, ?_⟩⟩
    · show p2.toIdeal.mem (e.invHom.toFun (e.toHom.toFun a))
      rw [e.left_inv]
      exact ha2
    · show ¬ p1.toIdeal.mem (e.invHom.toFun (e.toHom.toFun a))
      rw [e.left_inv]
      exact ha1
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => specMap e.invHom (c i), fun i j hij => hstrict_inv _ _ (hc i j hij)⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => specMap e.toHom (c i), fun i j hij => hstrict_to _ _ (hc i j hij)⟩

lemma iso_preserves_krullDimEq {A B : CRing} (e : CRingIso A B) (d : Nat) :
    hasKrullDimEq A d ↔ hasKrullDimEq B d := by
  constructor
  · rintro ⟨hd, hnd⟩
    exact ⟨(iso_preserves_krullDimAtLeast e d).mp hd,
           fun h => hnd ((iso_preserves_krullDimAtLeast e (d + 1)).mpr h)⟩
  · rintro ⟨hd, hnd⟩
    exact ⟨(iso_preserves_krullDimAtLeast e d).mpr hd,
           fun h => hnd ((iso_preserves_krullDimAtLeast e (d + 1)).mp h)⟩

lemma iso_preserves_isReduced {A B : CRing} (e : CRingIso A B) :
    IsReduced A ↔ IsReduced B := by
  constructor
  · intro hA b n hbn
    have ha : ringPow A (e.invHom.toFun b) n = A.zero := by
      rw [← hom_map_pow, hbn, hom_map_zero]
    have hz := hA (e.invHom.toFun b) n ha
    have hz2 := congrArg e.toHom.toFun hz
    rw [e.right_inv, hom_map_zero] at hz2
    exact hz2
  · intro hB a n han
    have hb : ringPow B (e.toHom.toFun a) n = B.zero := by
      rw [← hom_map_pow, han, hom_map_zero]
    have hz := hB (e.toHom.toFun a) n hb
    have hz2 := congrArg e.invHom.toFun hz
    rw [e.left_inv, hom_map_zero] at hz2
    exact hz2

lemma quot_ker_iso_of_surj {A B : CRing} (f : CRingHom A B)
    (hsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b) :
    Nonempty (CRingIso (QuotRing A (kerIdeal f)) B) := by
  let invFun : B.carrier → A.carrier := fun b => Classical.choose (hsurj b)
  have hinv : ∀ b, f.toFun (invFun b) = b := fun b => Classical.choose_spec (hsurj b)
  let toHom : CRingHom (QuotRing A (kerIdeal f)) B := {
    toFun := Quot.lift f.toFun (fun a1 a2 h => by
      have hsub : f.toFun (A.add a1 (A.neg a2)) = B.zero := h
      rw [f.map_add, hom_map_neg, cring_sub_eq_zero_iff] at hsub
      exact hsub)
    map_one := f.map_one
    map_add := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact f.map_add a b
    map_mul := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact f.map_mul a b
  }
  let invHom : CRingHom B (QuotRing A (kerIdeal f)) := {
    toFun := fun b => Quot.mk (idealRel A (kerIdeal f)) (invFun b)
    map_one := Quot.sound (by
      show f.toFun (A.add (invFun B.one) (A.neg A.one)) = B.zero
      rw [f.map_add, hom_map_neg, hinv, f.map_one, cring_add_right_neg])
    map_add := fun b1 b2 => Quot.sound (by
      show f.toFun (A.add (invFun (B.add b1 b2)) (A.neg (A.add (invFun b1) (invFun b2)))) = B.zero
      rw [f.map_add, hom_map_neg, f.map_add, hinv, hinv, hinv, cring_add_right_neg])
    map_mul := fun b1 b2 => Quot.sound (by
      show f.toFun (A.add (invFun (B.mul b1 b2)) (A.neg (A.mul (invFun b1) (invFun b2)))) = B.zero
      rw [f.map_add, hom_map_neg, f.map_mul, hinv, hinv, hinv, cring_add_right_neg])
  }
  refine ⟨⟨toHom, invHom, ?_, ?_⟩⟩
  · intro x
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (by
      show f.toFun (A.add (invFun (f.toFun a)) (A.neg a)) = B.zero
      rw [f.map_add, hom_map_neg, hinv, cring_add_right_neg])
  · intro b
    exact hinv b

lemma krullDimEq_of_ker_eq_and_surj {A B : CRing} (I : Ideal A) (f : CRingHom A B)
    (hI : ∀ a, I.mem a ↔ (kerIdeal f).mem a)
    (hsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b) (d : Nat) :
    hasKrullDimEq (QuotRing A I) d ↔ hasKrullDimEq B d := by
  have heq : I = kerIdeal f := ideal_ext hI
  subst heq
  obtain ⟨e⟩ := quot_ker_iso_of_surj f hsurj
  exact iso_preserves_krullDimEq e d

lemma krullDimAtLeast_of_ker_eq_and_surj {A B : CRing} (I : Ideal A) (f : CRingHom A B)
    (hI : ∀ a, I.mem a ↔ (kerIdeal f).mem a)
    (hsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b) (d : Nat) :
    hasKrullDimAtLeast (QuotRing A I) d ↔ hasKrullDimAtLeast B d := by
  have heq : I = kerIdeal f := ideal_ext hI
  subst heq
  obtain ⟨e⟩ := quot_ker_iso_of_surj f hsurj
  exact iso_preserves_krullDimAtLeast e d

lemma isReduced_of_ker_eq_and_surj {A B : CRing} (I : Ideal A) (f : CRingHom A B)
    (hI : ∀ a, I.mem a ↔ (kerIdeal f).mem a)
    (hsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b) :
    IsReduced (QuotRing A I) ↔ IsReduced B := by
  have heq : I = kerIdeal f := ideal_ext hI
  subst heq
  obtain ⟨e⟩ := quot_ker_iso_of_surj f hsurj
  exact iso_preserves_isReduced e

lemma field_krullDimEq_zero (F : FieldData) : hasKrullDimEq F.toCRing 0 := by
  have hdom := field_isIntegralDomain F
  have huniq : ∀ p : PrimeIdeal F.toCRing, p = zeroPrimeIdeal F.toCRing hdom := by
    intro p
    apply primeIdeal_ext
    intro a
    constructor
    · intro ha
      by_cases haz : a = F.zero
      · exact haz
      · have h1 : p.toIdeal.mem F.one := by
          rw [← F.mul_inv_cancel a haz, F.mul_comm]
          exact p.toIdeal.mul_mem_left (F.inv a) ha
        exact False.elim (p.one_not_mem h1)
    · intro haz
      rw [haz]
      exact p.toIdeal.zero_mem
  constructor
  · refine ⟨fun _ => zeroPrimeIdeal F.toCRing hdom, ?_⟩
    intro i j hij
    omega
  · rintro ⟨c, hc⟩
    have h01 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have hp0 := huniq (c ⟨0, by omega⟩)
    have hp1 := huniq (c ⟨1, by omega⟩)
    rcases h01 with ⟨_, a, ha1, ha0⟩
    rw [hp0] at ha0
    rw [hp1] at ha1
    exact ha0 ha1

/-! ### Part 4: Polynomial Ring `Poly R` Coefficient Calculus & Domain Property -/

def polyCoeff (R : CRing) (f : (Poly R).carrier) (n : Nat) : R.carrier :=
  Quot.lift (fun l => listCoeff R l n) (fun _ _ h => h n) f

lemma polyExt (R : CRing) {f g : (Poly R).carrier}
    (h : ∀ n : Nat, polyCoeff R f n = polyCoeff R g n) : f = g := by
  induction f using Quot.ind with | _ l1 =>
  induction g using Quot.ind with | _ l2 =>
  exact Quot.sound h

lemma listCoeff_add (R : CRing) (l1 l2 : List R.carrier) (n : Nat) :
    listCoeff R (listAdd R l1 l2) n = R.add (listCoeff R l1 n) (listCoeff R l2 n) := by
  induction l1 generalizing l2 n with
  | nil => exact (R.zero_add _).symm
  | cons a l1 ih =>
    cases l2 with
    | nil =>
      cases n with
      | zero => exact (cring_add_zero R a).symm
      | succ k => exact (cring_add_zero R (listCoeff R l1 k)).symm
    | cons b l2 =>
      cases n with
      | zero => rfl
      | succ k => exact ih l2 k

lemma listCoeff_neg (R : CRing) (l : List R.carrier) (n : Nat) :
    listCoeff R (listNeg R l) n = R.neg (listCoeff R l n) := by
  induction l generalizing n with
  | nil => exact (cring_neg_zero R).symm
  | cons _ l ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

lemma listCoeff_scale (R : CRing) (c : R.carrier) (l : List R.carrier) (n : Nat) :
    listCoeff R (listScale R c l) n = R.mul c (listCoeff R l n) := by
  induction l generalizing n with
  | nil => exact (cring_mul_zero R c).symm
  | cons _ l ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

lemma polyCoeff_zero (R : CRing) (n : Nat) :
    polyCoeff R (Poly R).zero n = R.zero := rfl

lemma polyCoeff_one_zero (R : CRing) :
    polyCoeff R (Poly R).one 0 = R.one := rfl

lemma polyCoeff_one_succ (R : CRing) (n : Nat) :
    polyCoeff R (Poly R).one (n + 1) = R.zero := rfl

lemma polyCoeff_add (R : CRing) (f g : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).add f g) n = R.add (polyCoeff R f n) (polyCoeff R g n) := by
  induction f using Quot.ind with | _ l1 =>
  induction g using Quot.ind with | _ l2 =>
  exact listCoeff_add R l1 l2 n

lemma polyCoeff_neg (R : CRing) (f : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).neg f) n = R.neg (polyCoeff R f n) := by
  induction f using Quot.ind with | _ l =>
  exact listCoeff_neg R l n

lemma polyCoeff_C_zero (R : CRing) (c : R.carrier) :
    polyCoeff R ((polyCHom R).toFun c) 0 = c := rfl

lemma polyCoeff_C_succ (R : CRing) (c : R.carrier) (n : Nat) :
    polyCoeff R ((polyCHom R).toFun c) (n + 1) = R.zero := rfl

lemma polyCoeff_X_zero (R : CRing) :
    polyCoeff R (polyX R) 0 = R.zero := rfl

lemma polyCoeff_X_one (R : CRing) :
    polyCoeff R (polyX R) 1 = R.one := rfl

lemma polyCoeff_X_ge_two (R : CRing) (n : Nat) :
    polyCoeff R (polyX R) (n + 2) = R.zero := rfl

lemma polyCoeff_mul_C (R : CRing) (c : R.carrier) (f : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).mul ((polyCHom R).toFun c) f) n = R.mul c (polyCoeff R f n) := by
  induction f using Quot.ind with | _ l =>
  show listCoeff R (listAdd R (listScale R c l) (R.zero :: listMul R [] l)) n = R.mul c (listCoeff R l n)
  rw [listCoeff_add, listCoeff_scale]
  have hz : listCoeff R (R.zero :: listMul R [] l) n = R.zero := by
    cases n with
    | zero => rfl
    | succ k => rfl
  rw [hz, cring_add_zero]

lemma polyCoeff_mul_X_zero (R : CRing) (f : (Poly R).carrier) :
    polyCoeff R ((Poly R).mul f (polyX R)) 0 = R.zero := by
  rw [(Poly R).mul_comm]
  induction f using Quot.ind with | _ l =>
  show listCoeff R (listAdd R (listScale R R.zero l) (R.zero :: listMul R [R.one] l)) 0 = R.zero
  rw [listCoeff_add, listCoeff_scale, cring_zero_mul, R.zero_add]
  rfl

lemma polyCoeff_mul_X_succ (R : CRing) (f : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).mul f (polyX R)) (n + 1) = polyCoeff R f n := by
  rw [(Poly R).mul_comm]
  induction f using Quot.ind with | _ l =>
  show listCoeff R (listAdd R (listScale R R.zero l)
    (R.zero :: listAdd R (listScale R R.one l) (R.zero :: listMul R [] l))) (n + 1) =
    listCoeff R l n
  rw [listCoeff_add, listCoeff_scale, cring_zero_mul, R.zero_add]
  show listCoeff R (listAdd R (listScale R R.one l) [R.zero]) n = listCoeff R l n
  rw [listCoeff_add, listCoeff_scale, R.one_mul]
  have hz : listCoeff R [R.zero] n = R.zero := by
    cases n with
    | zero => rfl
    | succ _ => rfl
  rw [hz, cring_add_zero]

lemma polyCoeff_mul_X_pow_lt (R : CRing) (f : (Poly R).carrier) (k n : Nat) (hn : n < k) :
    polyCoeff R ((Poly R).mul f (ringPow (Poly R) (polyX R) k)) n = R.zero := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    show polyCoeff R ((Poly R).mul f ((Poly R).mul (ringPow (Poly R) (polyX R) k) (polyX R))) n = R.zero
    rw [← (Poly R).mul_assoc]
    cases n with
    | zero => exact polyCoeff_mul_X_zero R _
    | succ m =>
      rw [polyCoeff_mul_X_succ]
      exact ih m (by omega)

lemma polyCoeff_mul_X_pow_add (R : CRing) (f : (Poly R).carrier) (k m : Nat) :
    polyCoeff R ((Poly R).mul f (ringPow (Poly R) (polyX R) k)) (k + m) = polyCoeff R f m := by
  induction k with
  | zero =>
    show polyCoeff R ((Poly R).mul f (Poly R).one) (0 + m) = polyCoeff R f m
    rw [cring_mul_one, Nat.zero_add]
  | succ k ih =>
    show polyCoeff R ((Poly R).mul f ((Poly R).mul (ringPow (Poly R) (polyX R) k) (polyX R))) ((k + 1) + m) =
      polyCoeff R f m
    have hidx : (k + 1) + m = (k + m) + 1 := by omega
    rw [← (Poly R).mul_assoc, hidx, polyCoeff_mul_X_succ, ih]

lemma poly_X_ne_zero (R : CRing) (h : R.one ≠ R.zero) : polyX R ≠ (Poly R).zero := by
  intro heq
  have h1 := congrArg (fun f => polyCoeff R f 1) heq
  exact h h1

lemma poly_C_inj (R : CRing) {a b : R.carrier}
    (h : (polyCHom R).toFun a = (polyCHom R).toFun b) : a = b :=
  congrArg (fun f => polyCoeff R f 0) h

lemma poly_mul_X_eq_zero (R : CRing) (f : (Poly R).carrier)
    (h : (Poly R).mul f (polyX R) = (Poly R).zero) : f = (Poly R).zero := by
  apply polyExt R
  intro n
  rw [← polyCoeff_mul_X_succ R f n, h]
  rfl

lemma poly_cons_zero (R : CRing) (l : List R.carrier) :
    (Quot.mk (polyRel R) (R.zero :: l) : (Poly R).carrier) =
    (Poly R).mul (Quot.mk (polyRel R) l) (polyX R) := by
  apply polyExt R
  intro n
  cases n with
  | zero =>
    have h0 := polyCoeff_mul_X_zero R (Quot.mk (polyRel R) l)
    rw [h0]
    rfl
  | succ k =>
    have hk := polyCoeff_mul_X_succ R (Quot.mk (polyRel R) l) k
    rw [hk]
    rfl

lemma poly_isIntegralDomain {R : CRing} (hdom : IsIntegralDomain R) : IsIntegralDomain (Poly R) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun f => polyCoeff R f 0) h
    exact hdom.1 h0
  · have hlist : ∀ l1 l2 : List R.carrier,
        (Poly R).mul (Quot.mk (polyRel R) l1) (Quot.mk (polyRel R) l2) = (Poly R).zero →
        (Quot.mk (polyRel R) l1 : (Poly R).carrier) = (Poly R).zero ∨
        (Quot.mk (polyRel R) l2 : (Poly R).carrier) = (Poly R).zero := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 _
        left
        rfl
      | cons a l1 ih1 =>
        intro l2
        induction l2 with
        | nil =>
          intro _
          right
          rfl
        | cons b l2 ih2 =>
          intro hmul
          have h0 : R.mul a b = R.zero := by
            have hz := congrArg (fun f => polyCoeff R f 0) hmul
            change listCoeff R (listAdd R (listScale R a (b :: l2)) (R.zero :: listMul R l1 (b :: l2))) 0 = R.zero at hz
            rw [listCoeff_add, listCoeff_scale] at hz
            have hadd0 : R.add (R.mul a b) R.zero = R.mul a b := cring_add_zero R _
            rw [← hadd0]
            exact hz
          cases hdom.2 a b h0 with
          | inl ha =>
            let f1 : (Poly R).carrier := Quot.mk (polyRel R) l1
            let f2 : (Poly R).carrier := Quot.mk (polyRel R) (b :: l2)
            have hstep : (Poly R).mul (Quot.mk (polyRel R) (a :: l1)) (Quot.mk (polyRel R) (b :: l2)) =
                         (Poly R).mul ((Poly R).mul f1 f2) (polyX R) := by
              rw [ha, poly_cons_zero R l1]
              change (Poly R).mul ((Poly R).mul f1 (polyX R)) f2 = (Poly R).mul ((Poly R).mul f1 f2) (polyX R)
              rw [(Poly R).mul_assoc f1 (polyX R) f2, (Poly R).mul_comm (polyX R) f2,
                  ← (Poly R).mul_assoc f1 f2 (polyX R)]
            rw [hstep] at hmul
            have hmul' := poly_mul_X_eq_zero R _ hmul
            cases ih1 (b :: l2) hmul' with
            | inl hl1 =>
              left
              rw [ha, poly_cons_zero R l1, hl1, cring_zero_mul]
            | inr hl2 => exact Or.inr hl2
          | inr hb =>
            let g1 : (Poly R).carrier := Quot.mk (polyRel R) (a :: l1)
            let g2 : (Poly R).carrier := Quot.mk (polyRel R) l2
            have hstep : (Poly R).mul (Quot.mk (polyRel R) (a :: l1)) (Quot.mk (polyRel R) (b :: l2)) =
                         (Poly R).mul ((Poly R).mul g1 g2) (polyX R) := by
              rw [hb, poly_cons_zero R l2]
              exact ((Poly R).mul_assoc g1 g2 (polyX R)).symm
            rw [hstep] at hmul
            have hmul' := poly_mul_X_eq_zero R _ hmul
            cases ih2 hmul' with
            | inl hl1 => exact Or.inl hl1
            | inr hl2 =>
              right
              rw [hb, poly_cons_zero R l2, hl2, cring_zero_mul]
    intro f g hfg
    induction f using Quot.ind with | _ l1 =>
    induction g using Quot.ind with | _ l2 =>
    exact hlist l1 l2 hfg

lemma ringPow_ne_zero {A : CRing} (hdom : IsIntegralDomain A) {a : A.carrier} (ha : a ≠ A.zero)
    (n : Nat) : ringPow A a n ≠ A.zero := by
  induction n with
  | zero => exact hdom.1
  | succ k ih =>
    intro h
    cases hdom.2 (ringPow A a k) a h with
    | inl h1 => exact ih h1
    | inr h2 => exact ha h2

/-! ### Part 5: Krull Dimension of `F[X]` is 1 -/

def IsDeg (F : FieldData) (f : (Poly F.toCRing).carrier) (d : Nat) : Prop :=
  polyCoeff F.toCRing f d ≠ F.zero ∧ ∀ m : Nat, d < m → polyCoeff F.toCRing f m = F.zero

lemma listCoeff_ge_len (R : CRing) (l : List R.carrier) (m : Nat) (hm : l.length ≤ m) :
    listCoeff R l m = R.zero := by
  induction l generalizing m with
  | nil => rfl
  | cons _ l ih =>
    cases m with
    | zero => simp at hm
    | succ k =>
      simp at hm
      exact ih k hm

lemma polyCoeff_mul_X_pow_ge (R : CRing) (f : (Poly R).carrier) (k n : Nat) (hn : k ≤ n) :
    polyCoeff R ((Poly R).mul f (ringPow (Poly R) (polyX R) k)) n = polyCoeff R f (n - k) := by
  have h : n = k + (n - k) := by omega
  calc polyCoeff R ((Poly R).mul f (ringPow (Poly R) (polyX R) k)) n
      = polyCoeff R ((Poly R).mul f (ringPow (Poly R) (polyX R) k)) (k + (n - k)) := by rw [← h]
    _ = polyCoeff R f (n - k) := polyCoeff_mul_X_pow_add R f k (n - k)

lemma poly_deg_bounded (F : FieldData) (n : Nat) (f : (Poly F.toCRing).carrier)
    (hb : ∀ m : Nat, n ≤ m → polyCoeff F.toCRing f m = F.zero) :
    f = (Poly F.toCRing).zero ∨ ∃ d : Nat, d < n ∧ IsDeg F f d := by
  induction n generalizing f with
  | zero =>
    left
    apply polyExt F.toCRing
    intro m
    exact hb m (Nat.zero_le m)
  | succ k ih =>
    by_cases hk : polyCoeff F.toCRing f k = F.zero
    · have hb' : ∀ m : Nat, k ≤ m → polyCoeff F.toCRing f m = F.zero := by
        intro m hm
        by_cases hmk : m = k
        · rw [hmk]; exact hk
        · exact hb m (by omega)
      cases ih f hb' with
      | inl hz => exact Or.inl hz
      | inr h =>
        obtain ⟨d, hd, his⟩ := h
        exact Or.inr ⟨d, by omega, his⟩
    · right
      refine ⟨k, Nat.lt_succ_self k, hk, ?_⟩
      intro m hm
      exact hb m hm

lemma poly_exists_deg (F : FieldData) (f : (Poly F.toCRing).carrier) (hf : f ≠ (Poly F.toCRing).zero) :
    ∃ d : Nat, IsDeg F f d := by
  induction f using Quot.ind with | _ l =>
  have hb : ∀ m : Nat, l.length ≤ m → polyCoeff F.toCRing (Quot.mk (polyRel F.toCRing) l) m = F.zero :=
    fun m hm => listCoeff_ge_len F.toCRing l m hm
  cases poly_deg_bounded F l.length (Quot.mk (polyRel F.toCRing) l) hb with
  | inl hz => exact False.elim (hf hz)
  | inr h =>
    obtain ⟨d, _, hd⟩ := h
    exact ⟨d, hd⟩

lemma poly_div_step (F : FieldData) (a b : (Poly F.toCRing).carrier) (da db : Nat)
    (ha : IsDeg F a da) (hb : IsDeg F b db) (hle : db ≤ da) :
    ∃ q r : (Poly F.toCRing).carrier,
      a = (Poly F.toCRing).add ((Poly F.toCRing).mul q b) r ∧
      (r = (Poly F.toCRing).zero ∨ ∃ dr : Nat, dr < da ∧ IsDeg F r dr) := by
  let P := Poly F.toCRing
  let c : F.carrier := F.mul (polyCoeff F.toCRing a da) (F.inv (polyCoeff F.toCRing b db))
  let q : P.carrier := P.mul ((polyCHom F.toCRing).toFun c) (ringPow P (polyX F.toCRing) (da - db))
  let r : P.carrier := P.add a (P.neg (P.mul q b))
  have hqb : P.mul q b =
      P.mul ((polyCHom F.toCRing).toFun c) (P.mul b (ringPow P (polyX F.toCRing) (da - db))) := by
    show P.mul (P.mul ((polyCHom F.toCRing).toFun c) (ringPow P (polyX F.toCRing) (da - db))) b =
         P.mul ((polyCHom F.toCRing).toFun c) (P.mul b (ringPow P (polyX F.toCRing) (da - db)))
    rw [P.mul_assoc, P.mul_comm (ringPow P (polyX F.toCRing) (da - db)) b]
  have hr_bound : ∀ m : Nat, da ≤ m → polyCoeff F.toCRing r m = F.zero := by
    intro m hm
    show polyCoeff F.toCRing (P.add a (P.neg (P.mul q b))) m = F.zero
    rw [polyCoeff_add, polyCoeff_neg, hqb, polyCoeff_mul_C,
        polyCoeff_mul_X_pow_ge F.toCRing b (da - db) m (by omega)]
    by_cases hmeq : m = da
    · rw [hmeq]
      have hidx : da - (da - db) = db := by omega
      rw [hidx]
      have hcb : F.mul c (polyCoeff F.toCRing b db) = polyCoeff F.toCRing a da := by
        show F.mul (F.mul (polyCoeff F.toCRing a da) (F.inv (polyCoeff F.toCRing b db))) (polyCoeff F.toCRing b db) =
             polyCoeff F.toCRing a da
        rw [F.mul_assoc, F.mul_comm (F.inv (polyCoeff F.toCRing b db)) (polyCoeff F.toCRing b db),
            F.mul_inv_cancel (polyCoeff F.toCRing b db) hb.1, cring_mul_one]
      rw [hcb, cring_add_right_neg]
    · have ha_m : polyCoeff F.toCRing a m = F.zero := ha.2 m (by omega)
      have hb_m : polyCoeff F.toCRing b (m - (da - db)) = F.zero := hb.2 _ (by omega)
      rw [ha_m, hb_m, cring_mul_zero, cring_neg_zero, F.zero_add]
  refine ⟨q, r, ?_, poly_deg_bounded F da r hr_bound⟩
  show a = P.add (P.mul q b) (P.add a (P.neg (P.mul q b)))
  rw [P.add_comm a (P.neg (P.mul q b)), ← P.add_assoc, cring_add_right_neg, P.zero_add]

lemma poly_euclid_aux (F : FieldData) (n : Nat) :
    ∀ a b : (Poly F.toCRing).carrier, ∀ da db : Nat,
      IsDeg F a da → IsDeg F b db → da ≤ n →
      ∃ q r : (Poly F.toCRing).carrier,
        a = (Poly F.toCRing).add ((Poly F.toCRing).mul q b) r ∧
        (r = (Poly F.toCRing).zero ∨ ∃ dr : Nat, dr < db ∧ IsDeg F r dr) := by
  induction n with
  | zero =>
    intro a b da db ha hb hle
    have hda : da = 0 := by omega
    subst hda
    by_cases hdb : db = 0
    · subst hdb
      obtain ⟨q, r, heq, hr⟩ := poly_div_step F a b 0 0 ha hb (Nat.le_refl 0)
      cases hr with
      | inl hrz => exact ⟨q, r, heq, Or.inl hrz⟩
      | inr hr_ex =>
        obtain ⟨dr, hdr, _⟩ := hr_ex
        omega
    · refine ⟨(Poly F.toCRing).zero, a, ?_, Or.inr ⟨0, by omega, ha⟩⟩
      rw [cring_zero_mul, (Poly F.toCRing).zero_add]
  | succ k ih =>
    intro a b da db ha hb hle
    by_cases hlt : da < db
    · refine ⟨(Poly F.toCRing).zero, a, ?_, Or.inr ⟨da, hlt, ha⟩⟩
      rw [cring_zero_mul, (Poly F.toCRing).zero_add]
    · obtain ⟨q1, r1, heq1, hr1⟩ := poly_div_step F a b da db ha hb (by omega)
      cases hr1 with
      | inl hrz =>
        exact ⟨q1, (Poly F.toCRing).zero, by rw [← hrz]; exact heq1, Or.inl rfl⟩
      | inr hr1_ex =>
        obtain ⟨dr1, hdr1, hr1deg⟩ := hr1_ex
        obtain ⟨q2, r2, heq2, hr2⟩ := ih r1 b dr1 db hr1deg hb (by omega)
        refine ⟨(Poly F.toCRing).add q1 q2, r2, ?_, hr2⟩
        rw [heq1, heq2, cring_right_distrib, (Poly F.toCRing).add_assoc]

lemma poly_euclid (F : FieldData) (a b : (Poly F.toCRing).carrier) (db : Nat) (hb : IsDeg F b db) :
    ∃ q r : (Poly F.toCRing).carrier,
      a = (Poly F.toCRing).add ((Poly F.toCRing).mul q b) r ∧
      (r = (Poly F.toCRing).zero ∨ ∃ dr : Nat, dr < db ∧ IsDeg F r dr) := by
  by_cases ha : a = (Poly F.toCRing).zero
  · refine ⟨(Poly F.toCRing).zero, (Poly F.toCRing).zero, ?_, Or.inl rfl⟩
    rw [ha, cring_zero_mul, (Poly F.toCRing).zero_add]
  · obtain ⟨da, hda⟩ := poly_exists_deg F a ha
    exact poly_euclid_aux F da a b da db hda hb (Nat.le_refl da)

lemma nat_well_ordered (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · refine ⟨n, hn, ?_⟩
      intro k hkn hk
      exact hlt ⟨k, hkn, hk⟩

lemma poly_ideal_principal (F : FieldData) (I : Ideal (Poly F.toCRing))
    (hne : ∃ f, I.mem f ∧ f ≠ (Poly F.toCRing).zero) :
    ∃ d : (Poly F.toCRing).carrier,
      I.mem d ∧ d ≠ (Poly F.toCRing).zero ∧ ∀ x, I.mem x → ∃ q, x = (Poly F.toCRing).mul q d := by
  have hex : ∃ deg : Nat, ∃ d, I.mem d ∧ d ≠ (Poly F.toCRing).zero ∧ IsDeg F d deg := by
    obtain ⟨f, hfI, hfnz⟩ := hne
    obtain ⟨deg, hdeg⟩ := poly_exists_deg F f hfnz
    exact ⟨deg, f, hfI, hfnz, hdeg⟩
  obtain ⟨db, ⟨d, hdI, hdnz, hddeg⟩, hmin⟩ := nat_well_ordered _ hex
  refine ⟨d, hdI, hdnz, ?_⟩
  intro x hxI
  obtain ⟨q, r, heq, hr⟩ := poly_euclid F x d db hddeg
  have hrI : I.mem r := by
    have hr_eq : r = (Poly F.toCRing).add x ((Poly F.toCRing).neg ((Poly F.toCRing).mul q d)) := by
      have hsub := congrArg (fun t => (Poly F.toCRing).add t ((Poly F.toCRing).neg ((Poly F.toCRing).mul q d))) heq
      rw [(Poly F.toCRing).add_comm ((Poly F.toCRing).mul q d) r,
          (Poly F.toCRing).add_assoc r, cring_add_right_neg, cring_add_zero] at hsub
      exact hsub.symm
    rw [hr_eq]
    exact ideal_sub_mem I hxI (I.mul_mem_left q hdI)
  cases hr with
  | inl hrz =>
    refine ⟨q, ?_⟩
    rw [heq, hrz, cring_add_zero]
  | inr hr_ex =>
    obtain ⟨dr, hdr, hrdeg⟩ := hr_ex
    have hrnz : r ≠ (Poly F.toCRing).zero := by
      intro hz
      have h0 : polyCoeff F.toCRing r dr = F.zero := by rw [hz]; rfl
      exact hrdeg.1 h0
    exact False.elim (hmin dr hdr ⟨r, hrI, hrnz, hrdeg⟩)

lemma polyEvalZero_X (F : FieldData) :
    (polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing) = F.zero := by
  show F.add F.zero (F.mul F.zero (F.add F.one (F.mul F.zero F.zero))) = F.zero
  rw [cring_zero_mul, F.zero_add]

lemma poly_krullDimEq_one (F : FieldData) : hasKrullDimEq (Poly F.toCRing) 1 := by
  have hdomF := field_isIntegralDomain F
  have hdomPF := poly_isIntegralDomain hdomF
  let p0 := zeroPrimeIdeal (Poly F.toCRing) hdomPF
  let p1 := specMap (polyEvalHom F.toCRing F.zero) (zeroPrimeIdeal F.toCRing hdomF)
  constructor
  · refine ⟨fun i => if i.val = 0 then p0 else p1, ?_⟩
    intro i j hij
    have hi : i.val = 0 := by omega
    have hj : j.val = 1 := by omega
    simp only [hi, hj]
    refine ⟨fun a ha => ?_, ⟨polyX F.toCRing, ?_, ?_⟩⟩
    · have haz : a = (Poly F.toCRing).zero := ha
      rw [haz]
      exact p1.toIdeal.zero_mem
    · exact polyEvalZero_X F
    · exact poly_X_ne_zero F.toCRing F.one_ne_zero
  · rintro ⟨c, hc⟩
    have h01 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have h12 := hc ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.lt_succ_self 1)
    let P0 := c ⟨0, by omega⟩
    let P1 := c ⟨1, by omega⟩
    let P2 := c ⟨2, by omega⟩
    obtain ⟨_, f, hf1, hf0⟩ := h01
    have hfnz : f ≠ (Poly F.toCRing).zero := by
      intro hz
      rw [hz] at hf0
      exact hf0 P0.toIdeal.zero_mem
    obtain ⟨d, hd1, hdnz, hdgen⟩ := poly_ideal_principal F P1.toIdeal ⟨f, hf1, hfnz⟩
    obtain ⟨hsub12, g, hg2, hg1⟩ := h12
    let J : Ideal (Poly F.toCRing) := {
      mem := fun x => ∃ a b : (Poly F.toCRing).carrier,
        x = (Poly F.toCRing).add ((Poly F.toCRing).mul a d) ((Poly F.toCRing).mul b g)
      zero_mem := ⟨(Poly F.toCRing).zero, (Poly F.toCRing).zero, by
        rw [cring_zero_mul, cring_zero_mul, (Poly F.toCRing).zero_add]⟩
      add_mem := fun ⟨a1, b1, hx1⟩ ⟨a2, b2, hx2⟩ =>
        ⟨(Poly F.toCRing).add a1 a2, (Poly F.toCRing).add b1 b2, by
          rw [hx1, hx2, cring_right_distrib, cring_right_distrib,
              (Poly F.toCRing).add_assoc, ← (Poly F.toCRing).add_assoc ((Poly F.toCRing).mul b1 g),
              (Poly F.toCRing).add_comm ((Poly F.toCRing).mul b1 g) ((Poly F.toCRing).mul a2 d),
              (Poly F.toCRing).add_assoc ((Poly F.toCRing).mul a2 d), ← (Poly F.toCRing).add_assoc]⟩
      mul_mem_left := fun r => fun ⟨a, b, hx⟩ =>
        ⟨(Poly F.toCRing).mul r a, (Poly F.toCRing).mul r b, by
          rw [hx, (Poly F.toCRing).left_distrib, (Poly F.toCRing).mul_assoc, (Poly F.toCRing).mul_assoc]⟩
    }
    have hJP2 : ∀ x, J.mem x → P2.toIdeal.mem x := by
      rintro x ⟨a, b, rfl⟩
      exact P2.toIdeal.add_mem (P2.toIdeal.mul_mem_left a (hsub12 d hd1)) (P2.toIdeal.mul_mem_left b hg2)
    have hdJ : J.mem d := ⟨(Poly F.toCRing).one, (Poly F.toCRing).zero, by
      rw [(Poly F.toCRing).one_mul, cring_zero_mul, cring_add_zero]⟩
    have hgJ : J.mem g := ⟨(Poly F.toCRing).zero, (Poly F.toCRing).one, by
      rw [cring_zero_mul, (Poly F.toCRing).zero_add, (Poly F.toCRing).one_mul]⟩
    obtain ⟨e, heJ, henz, hegen⟩ := poly_ideal_principal F J ⟨d, hdJ, hdnz⟩
    obtain ⟨u, hdu⟩ := hegen d hdJ
    have hdu1 : P1.toIdeal.mem ((Poly F.toCRing).mul u e) := by rw [← hdu]; exact hd1
    cases P1.mul_mem_or u e hdu1 with
    | inl hu1 =>
      obtain ⟨v, huv⟩ := hdgen u hu1
      have hmul : (Poly F.toCRing).mul d ((Poly F.toCRing).add (Poly F.toCRing).one
          ((Poly F.toCRing).neg ((Poly F.toCRing).mul v e))) = (Poly F.toCRing).zero := by
        rw [(Poly F.toCRing).left_distrib, cring_mul_one, cring_mul_neg]
        have h1 : (Poly F.toCRing).mul d ((Poly F.toCRing).mul v e) = d := by
          calc (Poly F.toCRing).mul d ((Poly F.toCRing).mul v e)
              = (Poly F.toCRing).mul ((Poly F.toCRing).mul v d) e := by
                  rw [(Poly F.toCRing).mul_comm v d, (Poly F.toCRing).mul_assoc]
            _ = (Poly F.toCRing).mul u e := by rw [← huv]
            _ = d := hdu.symm
        rw [h1, cring_add_right_neg]
      cases hdomPF.2 _ _ hmul with
      | inl hdz => exact hdnz hdz
      | inr hve =>
        have h1eq : (Poly F.toCRing).one = (Poly F.toCRing).mul v e :=
          (cring_sub_eq_zero_iff (Poly F.toCRing) _ _).mp hve
        have h1P2 : P2.toIdeal.mem (Poly F.toCRing).one := by
          rw [h1eq]
          exact hJP2 _ (J.mul_mem_left v heJ)
        exact P2.one_not_mem h1P2
    | inr he1 =>
      obtain ⟨w, hgw⟩ := hegen g hgJ
      have hgP1 : P1.toIdeal.mem g := by
        rw [hgw]
        exact P1.toIdeal.mul_mem_left w he1
      exact hg1 hgP1

/-! ### Part 6: Shear Orbit Maps, Prime Chain `(0) ⊊ (x) ⊊ (x,y)`, Pillars 2 & 3 -/

def shearEvX0 (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) (Poly F.toCRing) :=
  polyEval2Hom (compHom (polyCHom F.toCRing) (polyEvalHom F.toCRing F.zero)) (polyX F.toCRing)

def shearEvXY0 (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) F.toCRing :=
  polyEval2Hom (polyEvalHom F.toCRing F.zero) F.zero

lemma polyEval2Hom_C {R S : CRing} (φ : CRingHom R S) (b : S.carrier) (r : R.carrier) :
    (polyEval2Hom φ b).toFun ((polyCHom R).toFun r) = φ.toFun r := by
  show S.add (φ.toFun r) (S.mul b S.zero) = φ.toFun r
  rw [cring_mul_zero, cring_add_zero]

lemma polyEval2Hom_X {R S : CRing} (φ : CRingHom R S) (b : S.carrier) :
    (polyEval2Hom φ b).toFun (polyX R) = b := by
  show S.add (φ.toFun R.zero) (S.mul b (S.add (φ.toFun R.one) (S.mul b S.zero))) = b
  rw [hom_map_zero, φ.map_one, cring_mul_zero, cring_add_zero, cring_mul_one, S.zero_add]

lemma shearEvXY0_eq_comp (F : FieldData) (g : (Poly (Poly F.toCRing)).carrier) :
    (shearEvXY0 F).toFun g =
    (polyEvalHom F.toCRing F.zero).toFun ((shearEvX0 F).toFun g) := by
  induction g using Quot.ind with | _ l =>
  induction l with
  | nil =>
    show F.zero = (polyEvalHom F.toCRing F.zero).toFun (Poly F.toCRing).zero
    rw [hom_map_zero]
  | cons a l ih =>
    show F.add ((polyEvalHom F.toCRing F.zero).toFun a) (F.mul F.zero (listEval2 _ _ l)) =
         (polyEvalHom F.toCRing F.zero).toFun ((Poly F.toCRing).add ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun a))
           ((Poly F.toCRing).mul (polyX F.toCRing) (listEval2 _ _ l)))
    rw [cring_zero_mul, cring_add_zero]
    rw [(polyEvalHom F.toCRing F.zero).map_add, (polyEvalHom F.toCRing F.zero).map_mul]
    have hx0 : (polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing) = F.zero := polyEvalZero_X F
    have hc0 : (polyEvalHom F.toCRing F.zero).toFun ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun a)) =
               (polyEvalHom F.toCRing F.zero).toFun a :=
      polyEval2Hom_C (idHom F.toCRing) F.zero _
    rw [hc0, hx0, cring_zero_mul, cring_add_zero]

lemma shearEvXY0_comp_shearOrbitMap (F : FieldData) (g : (Poly (Poly F.toCRing)).carrier) :
    (shearEvXY0 F).toFun ((shearOrbitMap F).toFun g) = (shearEvXY0 F).toFun g := by
  induction g using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons a l _ =>
    have hstep : (shearOrbitMap F).toFun (Quot.mk _ (a :: l)) =
        (Poly (Poly F.toCRing)).add ((polyCHom (Poly F.toCRing)).toFun a)
          ((Poly (Poly F.toCRing)).mul
            ((Poly (Poly F.toCRing)).mul ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing)) (polyX (Poly F.toCRing)))
            ((shearOrbitMap F).toFun (Quot.mk _ l))) := rfl
    rw [hstep, (shearEvXY0 F).map_add, (shearEvXY0 F).map_mul, (shearEvXY0 F).map_mul]
    have hC : ∀ r : (Poly F.toCRing).carrier,
        (shearEvXY0 F).toFun ((polyCHom (Poly F.toCRing)).toFun r) = (polyEvalHom F.toCRing F.zero).toFun r :=
      fun r => polyEval2Hom_C _ _ r
    have hY : (shearEvXY0 F).toFun (polyX (Poly F.toCRing)) = F.zero :=
      polyEval2Hom_X _ _
    rw [hC a, hY, cring_mul_zero, cring_zero_mul, cring_add_zero]
    show (polyEvalHom F.toCRing F.zero).toFun a =
         F.add ((polyEvalHom F.toCRing F.zero).toFun a)
               (F.mul F.zero (listEval2 (polyEvalHom F.toCRing F.zero) F.zero l))
    rw [cring_zero_mul, cring_add_zero]

lemma shearOrbitMap_coeff (F : FieldData) (f : (Poly (Poly F.toCRing)).carrier) (n : Nat) :
    polyCoeff (Poly F.toCRing) ((shearOrbitMap F).toFun f) n =
    (Poly F.toCRing).mul (polyCoeff (Poly F.toCRing) f n) (ringPow (Poly F.toCRing) (polyX F.toCRing) n) := by
  let A := Poly F.toCRing
  let xGen := (polyCHom A).toFun (polyX F.toCRing)
  induction f using Quot.ind with | _ l =>
  induction l generalizing n with
  | nil =>
    show A.zero = A.mul A.zero (ringPow A (polyX F.toCRing) n)
    rw [cring_zero_mul]
  | cons a l ih =>
    have hstep : (shearOrbitMap F).toFun (Quot.mk (polyRel A) (a :: l)) =
        (Poly A).add ((polyCHom A).toFun a)
          ((Poly A).mul xGen ((Poly A).mul ((shearOrbitMap F).toFun (Quot.mk (polyRel A) l)) (polyX A))) := by
      show (Poly A).add ((polyCHom A).toFun a)
            ((Poly A).mul ((Poly A).mul xGen (polyX A)) ((shearOrbitMap F).toFun (Quot.mk (polyRel A) l))) = _
      rw [(Poly A).mul_assoc, (Poly A).mul_comm (polyX A)]
    rw [hstep, polyCoeff_add, polyCoeff_mul_C]
    cases n with
    | zero =>
      rw [polyCoeff_C_zero, polyCoeff_mul_X_zero, cring_mul_zero, cring_add_zero]
      show a = A.mul a A.one
      rw [cring_mul_one]
    | succ k =>
      rw [polyCoeff_C_succ, A.zero_add, polyCoeff_mul_X_succ, ih k]
      show A.mul (polyX F.toCRing) (A.mul (listCoeff A l k) (ringPow A (polyX F.toCRing) k)) =
           A.mul (listCoeff A l k) (A.mul (ringPow A (polyX F.toCRing) k) (polyX F.toCRing))
      rw [A.mul_comm (polyX F.toCRing) _, A.mul_assoc]

lemma shearOrbitMap_inj (F : FieldData) {f : (Poly (Poly F.toCRing)).carrier}
    (hf : (shearOrbitMap F).toFun f = (Poly (Poly F.toCRing)).zero) :
    f = (Poly (Poly F.toCRing)).zero := by
  have hdomA := poly_isIntegralDomain (field_isIntegralDomain F)
  have hxnz := poly_X_ne_zero F.toCRing F.one_ne_zero
  apply polyExt (Poly F.toCRing)
  intro n
  have hn := congrArg (fun g => polyCoeff (Poly F.toCRing) g n) hf
  rw [shearOrbitMap_coeff] at hn
  cases hdomA.2 _ _ hn with
  | inl h => exact h
  | inr h => exact False.elim (ringPow_ne_zero hdomA hxnz n h)

lemma pillar2 : Pillar2OrbitNotLocallyClosed := by
  intro F hlc
  let A := Poly F.toCRing
  let B := Poly A
  have hdomF := field_isIntegralDomain F
  have hdomA := poly_isIntegralDomain hdomF
  have hdomB := poly_isIntegralDomain hdomA
  let p00 := zeroPrimeIdeal B hdomB
  let px := specMap (shearEvX0 F) (zeroPrimeIdeal A hdomA)
  let pxy := specMap (shearEvXY0 F) (zeroPrimeIdeal F.toCRing hdomF)
  have himg_p00 : specImage (shearOrbitMap F) p00 := by
    refine ⟨p00, ?_⟩
    apply primeIdeal_ext
    intro f
    constructor
    · intro hf
      exact shearOrbitMap_inj F hf
    · intro hf
      have hf0 : f = B.zero := hf
      rw [hf0]
      exact hom_map_zero (shearOrbitMap F)
  have himg_pxy : specImage (shearOrbitMap F) pxy := by
    refine ⟨pxy, ?_⟩
    apply primeIdeal_ext
    intro f
    show (shearEvXY0 F).toFun ((shearOrbitMap F).toFun f) = F.zero ↔ (shearEvXY0 F).toFun f = F.zero
    rw [shearEvXY0_comp_shearOrbitMap]
  have hnimg_px : ¬ specImage (shearOrbitMap F) px := by
    rintro ⟨q, hq⟩
    let xGen : B.carrier := (polyCHom A).toFun (polyX F.toCRing)
    have hx_mem : px.toIdeal.mem xGen := by
      show (shearEvX0 F).toFun ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing)) = (Poly F.toCRing).zero
      dsimp only [shearEvX0]
      rw [polyEval2Hom_C]
      show (polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing)) = (Poly F.toCRing).zero
      rw [polyEvalZero_X F, hom_map_zero]
    have hxq : q.toIdeal.mem ((shearOrbitMap F).toFun xGen) := by
      rw [← hq] at hx_mem
      exact hx_mem
    have hmap_x : (shearOrbitMap F).toFun xGen = xGen := by
      dsimp only [shearOrbitMap, xGen]
      rw [polyEval2Hom_C]
    have hmap_y : (shearOrbitMap F).toFun (polyX A) = B.mul (polyX A) xGen := by
      dsimp only [shearOrbitMap, xGen, B, A]
      rw [polyEval2Hom_X, (Poly (Poly F.toCRing)).mul_comm]
    have hyq : q.toIdeal.mem ((shearOrbitMap F).toFun (polyX A)) := by
      rw [hmap_y]
      rw [hmap_x] at hxq
      exact q.toIdeal.mul_mem_left (polyX A) hxq
    have hy_mem : px.toIdeal.mem (polyX A) := by
      rw [← hq]
      exact hyq
    have hev_y : (shearEvX0 F).toFun (polyX A) = A.zero := hy_mem
    have hev_y_val : (shearEvX0 F).toFun (polyX A) = polyX F.toCRing := by
      dsimp only [shearEvX0, A]
      exact polyEval2Hom_X _ _
    rw [hev_y_val] at hev_y
    exact poly_X_ne_zero F.toCRing F.one_ne_zero hev_y
  rcases hlc with ⟨U, Z, ⟨IU, hU⟩, ⟨IZ, hZ⟩, hUZ⟩
  have hZ_px : Z px := by
    have hZp00 : Z p00 := ((hUZ p00).mp himg_p00).2
    rw [hZ p00] at hZp00
    rw [hZ px]
    intro a ha
    have ha0 : a = B.zero := hZp00 a ha
    rw [ha0]
    exact px.toIdeal.zero_mem
  have hU_px : U px := by
    have hUpxy : U pxy := ((hUZ pxy).mp himg_pxy).1
    rw [hU pxy] at hUpxy
    rw [hU px]
    obtain ⟨a, haIU, hanot⟩ := hUpxy
    refine ⟨a, haIU, fun hax => hanot ?_⟩
    show (shearEvXY0 F).toFun a = F.zero
    rw [shearEvXY0_eq_comp]
    have hax0 : (shearEvX0 F).toFun a = A.zero := hax
    rw [hax0, hom_map_zero]
  exact hnimg_px ((hUZ px).mpr ⟨hU_px, hZ_px⟩)

lemma poly_cons_eq (R : CRing) (c : R.carrier) (l : List R.carrier) :
    (Poly R).add ((polyCHom R).toFun c) ((Poly R).mul (polyX R) (Quot.mk (polyRel R) l)) =
    Quot.mk (polyRel R) (c :: l) := by
  apply polyExt R
  intro n
  have hm : (Poly R).mul (polyX R) (Quot.mk (polyRel R) l) =
            (Poly R).mul (Quot.mk (polyRel R) l) (polyX R) := (Poly R).mul_comm _ _
  rw [polyCoeff_add, hm]
  cases n with
  | zero =>
    have hcz : polyCoeff R ((polyCHom R).toFun c) 0 = c := rfl
    have hxz : polyCoeff R ((Poly R).mul (Quot.mk (polyRel R) l) (polyX R)) 0 = R.zero :=
      polyCoeff_mul_X_zero R (Quot.mk (polyRel R) l)
    rw [hcz, hxz, cring_add_zero]
    rfl
  | succ k =>
    have hcs : polyCoeff R ((polyCHom R).toFun c) (k + 1) = R.zero := rfl
    have hxs : polyCoeff R ((Poly R).mul (Quot.mk (polyRel R) l) (polyX R)) (k + 1) =
        polyCoeff R (Quot.mk (polyRel R) l) k :=
      polyCoeff_mul_X_succ R (Quot.mk (polyRel R) l) k
    rw [hcs, hxs, R.zero_add]
    rfl

lemma shearOrbitP1_surj (F : FieldData) (g : (Poly F.toCRing).carrier) :
    ∃ G : (Poly (Poly F.toCRing)).carrier, (shearOrbitP1 F).toFun G = g := by
  induction g using Quot.ind with | _ l =>
  refine ⟨Quot.mk (polyRel (Poly F.toCRing)) (l.map (fun c => (polyCHom F.toCRing).toFun c)), ?_⟩
  induction l with
  | nil => rfl
  | cons c l ih =>
    change (Poly F.toCRing).add
      ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.one).toFun ((polyCHom F.toCRing).toFun c)))
      ((Poly F.toCRing).mul (polyX F.toCRing)
        ((shearOrbitP1 F).toFun (Quot.mk (polyRel (Poly F.toCRing)) (l.map (fun c => (polyCHom F.toCRing).toFun c))))) =
      Quot.mk (polyRel F.toCRing) (c :: l)
    have hev : (polyEvalHom F.toCRing F.one).toFun ((polyCHom F.toCRing).toFun c) = c :=
      polyEval2Hom_C (idHom F.toCRing) F.one c
    rw [hev, ih]
    exact poly_cons_eq F.toCRing c l

lemma polyEvalZero_surj (F : FieldData) (c : F.carrier) :
    ∃ f : (Poly F.toCRing).carrier, (polyEvalHom F.toCRing F.zero).toFun f = c := by
  refine ⟨(polyCHom F.toCRing).toFun c, ?_⟩
  show F.add c (F.mul F.zero F.zero) = c
  rw [cring_mul_zero, cring_add_zero]

lemma ker_polyEvalZero_eq_principal_X (F : FieldData) (f : (Poly F.toCRing).carrier) :
    (principalIdeal (Poly F.toCRing) (polyX F.toCRing)).mem f ↔
    (kerIdeal (polyEvalHom F.toCRing F.zero)).mem f := by
  constructor
  · rintro ⟨r, rfl⟩
    show (polyEvalHom F.toCRing F.zero).toFun ((Poly F.toCRing).mul r (polyX F.toCRing)) = F.zero
    rw [(polyEvalHom F.toCRing F.zero).map_mul, polyEvalZero_X, cring_mul_zero]
  · intro hf
    induction f using Quot.ind with | _ l =>
    cases l with
    | nil =>
      exact ⟨(Poly F.toCRing).zero, (cring_zero_mul (Poly F.toCRing) _).symm⟩
    | cons a l' =>
      have ha : a = F.zero := by
        have h0 : (polyEvalHom F.toCRing F.zero).toFun (Quot.mk (polyRel F.toCRing) (a :: l')) = F.zero := hf
        change F.add a (F.mul F.zero (listEval2 (idHom F.toCRing) F.zero l')) = F.zero at h0
        rw [cring_zero_mul, cring_add_zero] at h0
        exact h0
      refine ⟨Quot.mk (polyRel F.toCRing) l', ?_⟩
      rw [ha, poly_cons_zero]

lemma shearOrbitP0_eq_comp (F : FieldData) (g : (Poly (Poly F.toCRing)).carrier) :
    (shearOrbitP0 F).toFun g = (polyCHom F.toCRing).toFun ((shearEvXY0 F).toFun g) := by
  induction g using Quot.ind with | _ l =>
  induction l with
  | nil =>
    show (Poly F.toCRing).zero = (polyCHom F.toCRing).toFun F.zero
    exact (hom_map_zero (polyCHom F.toCRing)).symm
  | cons a l _ =>
    show (Poly F.toCRing).add ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun a))
           ((Poly F.toCRing).mul (Poly F.toCRing).zero _) =
         (polyCHom F.toCRing).toFun (F.add ((polyEvalHom F.toCRing F.zero).toFun a) (F.mul F.zero _))
    rw [cring_zero_mul, cring_add_zero, cring_zero_mul, cring_add_zero]

lemma shearEvXY0_surj (F : FieldData) (c : F.carrier) :
    ∃ g : (Poly (Poly F.toCRing)).carrier, (shearEvXY0 F).toFun g = c := by
  refine ⟨(polyCHom (Poly F.toCRing)).toFun ((polyCHom F.toCRing).toFun c), ?_⟩
  show F.add (F.add c (F.mul F.zero F.zero)) (F.mul F.zero F.zero) = c
  rw [cring_zero_mul, cring_add_zero, cring_add_zero]

lemma pillar3 : Pillar3DimensionFormulaAndJump := by
  intro F
  have hdim1 : hasKrullDimEq (Poly F.toCRing) 1 := poly_krullDimEq_one F
  have hdim0F : hasKrullDimEq F.toCRing 0 := field_krullDimEq_zero F
  refine ⟨hdim1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (krullDimEq_of_ker_eq_and_surj (kerIdeal (shearOrbitP1 F)) (shearOrbitP1 F)
      (fun _ => Iff.rfl) (shearOrbitP1_surj F) 1).mpr hdim1
  · exact (krullDimEq_of_ker_eq_and_surj
      (principalIdeal (Poly F.toCRing) (polyX F.toCRing))
      (polyEvalHom F.toCRing F.zero)
      (ker_polyEvalZero_eq_principal_X F)
      (polyEvalZero_surj F) 0).mpr hdim0F
  · have hker : ∀ g, (kerIdeal (shearOrbitP0 F)).mem g ↔ (kerIdeal (shearEvXY0 F)).mem g := by
      intro g
      show (shearOrbitP0 F).toFun g = (Poly F.toCRing).zero ↔ (shearEvXY0 F).toFun g = F.zero
      rw [shearOrbitP0_eq_comp]
      constructor
      · intro h
        rw [← hom_map_zero (polyCHom F.toCRing)] at h
        exact poly_C_inj F.toCRing h
      · intro h
        rw [h]
        exact hom_map_zero (polyCHom F.toCRing)
    exact (krullDimEq_of_ker_eq_and_surj (kerIdeal (shearOrbitP0 F)) (shearEvXY0 F)
      hker (shearEvXY0_surj F) 0).mpr hdim0F
  · have hker0 : ∀ f, (principalIdeal (Poly F.toCRing) (Poly F.toCRing).zero).mem f ↔
        (kerIdeal (idHom (Poly F.toCRing))).mem f := by
      intro f
      constructor
      · rintro ⟨r, rfl⟩
        exact cring_mul_zero (Poly F.toCRing) r
      · intro hf
        have hfz : f = (Poly F.toCRing).zero := hf
        exact ⟨(Poly F.toCRing).zero, by rw [hfz, cring_zero_mul]⟩
    exact (krullDimEq_of_ker_eq_and_surj
      (principalIdeal (Poly F.toCRing) (Poly F.toCRing).zero)
      (idHom (Poly F.toCRing)) hker0 (fun b => ⟨b, rfl⟩) 1).mpr hdim1
  · have hker_inj : ∀ g, (kerIdeal (shearOrbitMap F)).mem g ↔
        (kerIdeal (idHom (Poly (Poly F.toCRing)))).mem g := by
      intro g
      constructor
      · exact shearOrbitMap_inj F
      · intro hg
        have hgz : g = (Poly (Poly F.toCRing)).zero := hg
        rw [hgz]
        exact hom_map_zero (shearOrbitMap F)
    rw [krullDimAtLeast_of_ker_eq_and_surj (kerIdeal (shearOrbitMap F))
        (idHom (Poly (Poly F.toCRing))) hker_inj (fun b => ⟨b, rfl⟩) 2]
    have hdomF := field_isIntegralDomain F
    have hdomA := poly_isIntegralDomain hdomF
    have hdomB := poly_isIntegralDomain hdomA
    let p00 := zeroPrimeIdeal (Poly (Poly F.toCRing)) hdomB
    let px := specMap (shearEvX0 F) (zeroPrimeIdeal (Poly F.toCRing) hdomA)
    let pxy := specMap (shearEvXY0 F) (zeroPrimeIdeal F.toCRing hdomF)
    have h0x : primeStrictSub p00 px := by
      refine ⟨fun a ha => ?_, ⟨(polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing), ?_, ?_⟩⟩
      · have haz : a = (Poly (Poly F.toCRing)).zero := ha
        rw [haz]
        exact px.toIdeal.zero_mem
      · show (shearEvX0 F).toFun ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing)) = (Poly F.toCRing).zero
        show (Poly F.toCRing).add ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing)))
          ((Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).zero) = (Poly F.toCRing).zero
        rw [polyEvalZero_X F, cring_mul_zero, cring_add_zero]
        exact hom_map_zero (polyCHom F.toCRing)
      · intro h
        have hc := congrArg (fun t => polyCoeff (Poly F.toCRing) t 0) h
        exact poly_X_ne_zero F.toCRing F.one_ne_zero hc
    have hxy : primeStrictSub px pxy := by
      refine ⟨fun a ha => ?_, ⟨polyX (Poly F.toCRing), ?_, ?_⟩⟩
      · show (shearEvXY0 F).toFun a = F.zero
        rw [shearEvXY0_eq_comp]
        have ha0 : (shearEvX0 F).toFun a = (Poly F.toCRing).zero := ha
        rw [ha0, hom_map_zero]
      · show (shearEvXY0 F).toFun (polyX (Poly F.toCRing)) = F.zero
        show F.add ((polyEvalHom F.toCRing F.zero).toFun (Poly F.toCRing).zero) (F.mul F.zero _) = F.zero
        rw [hom_map_zero, cring_zero_mul, F.zero_add]
      · intro h
        have hev : (shearEvX0 F).toFun (polyX (Poly F.toCRing)) = polyX F.toCRing := by
          show (Poly F.toCRing).add ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun (Poly F.toCRing).zero))
            ((Poly F.toCRing).mul (polyX F.toCRing)
              ((Poly F.toCRing).add ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun (Poly F.toCRing).one))
                ((Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).zero))) = polyX F.toCRing
          rw [hom_map_zero, hom_map_zero, (polyEvalHom F.toCRing F.zero).map_one,
              (polyCHom F.toCRing).map_one, cring_mul_zero, cring_add_zero, cring_mul_one, (Poly F.toCRing).zero_add]
        have h0 : (shearEvX0 F).toFun (polyX (Poly F.toCRing)) = (Poly F.toCRing).zero := h
        rw [hev] at h0
        exact poly_X_ne_zero F.toCRing F.one_ne_zero h0
    have h0xy : primeStrictSub p00 pxy := by
      refine ⟨fun a ha => hxy.1 a (h0x.1 a ha), ⟨polyX (Poly F.toCRing), ?_, ?_⟩⟩
      · show (shearEvXY0 F).toFun (polyX (Poly F.toCRing)) = F.zero
        show F.add ((polyEvalHom F.toCRing F.zero).toFun (Poly F.toCRing).zero) (F.mul F.zero _) = F.zero
        rw [hom_map_zero, cring_zero_mul, F.zero_add]
      · intro h
        have hc := congrArg (fun t => polyCoeff (Poly F.toCRing) t 1) h
        exact (poly_isIntegralDomain hdomF).1 hc
    refine ⟨fun i => if i.val = 0 then p00 else if i.val = 1 then px else pxy, ?_⟩
    intro i j hij
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    cases hi with
    | inl hi0 =>
      have hj : j.val = 1 ∨ j.val = 2 := by omega
      cases hj with
      | inl hj1 => simp [hi0, hj1]; exact h0x
      | inr hj2 => simp [hi0, hj2]; exact h0xy
    | inr hi1 =>
      have hj2 : j.val = 2 := by omega
      simp [hi1, hj2]
      exact hxy

/-! ### Part 7: Binomial Theorem, Euclid's Lemma, Freshman's Dream & Pillar 4 -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

lemma binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m
      induction m with
      | zero =>
        intro r hr
        cases r with
        | zero => omega
        | succ _ => rfl
      | succ m ihm =>
        intro r hr
        cases r with
        | zero => omega
        | succ r =>
          show binom m r + binom m (r + 1) = 0
          rw [ihm r (by omega), ihm (r + 1) (by omega)]
    show binom k k + binom k (k + 1) = 1
    rw [ih, hgt k (k + 1) (Nat.lt_succ_self k)]

lemma binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show binom k 0 + binom k 1 = k + 1
    have hk0 : binom k 0 = 1 := by cases k <;> rfl
    rw [ih, hk0]
    exact Nat.add_comm 1 k

lemma mul_binom_succ (n j : Nat) : (j + 1) * binom (n + 1) (j + 1) = (n + 1) * binom n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ k =>
      show (k + 2) * (binom 0 (k + 1) + binom 0 (k + 2)) = 1 * binom 0 (k + 1)
      rfl
  | succ n ihn =>
    cases j with
    | zero =>
      show 1 * binom (n + 2) 1 = (n + 2) * binom (n + 1) 0
      have hb : binom (n + 1) 0 = 1 := rfl
      rw [binom_one, hb, Nat.one_mul, Nat.mul_one]
    | succ j =>
      show (j + 2) * (binom (n + 1) (j + 1) + binom (n + 1) (j + 2)) =
           (n + 2) * binom (n + 1) (j + 1)
      have h1 := ihn j
      have h2 := ihn (j + 1)
      have h3 : (j + 2) * (binom (n + 1) (j + 1) + binom (n + 1) (j + 2)) =
          (j + 1) * binom (n + 1) (j + 1) + binom (n + 1) (j + 1) + (j + 2) * binom (n + 1) (j + 2) := by
        rw [Nat.mul_add, Nat.succ_mul (j + 1)]
      rw [h3, h1, h2]
      have h4 : (n + 1) * binom n j + binom (n + 1) (j + 1) + (n + 1) * binom n (j + 1) =
          (n + 1) * (binom n j + binom n (j + 1)) + binom (n + 1) (j + 1) := by
        rw [Nat.mul_add]
        omega
      rw [h4]
      have h5 : binom n j + binom n (j + 1) = binom (n + 1) (j + 1) := rfl
      rw [h5, Nat.succ_mul (n + 1)]

lemma euclid_lemma_aux (a : Nat) :
    ∀ p b : Nat, IsNatPrime p → 0 < a → ¬ (p ∣ a) → p ∣ a * b → p ∣ b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro p b hp ha_pos hndvd hmul
    have hp2 : 2 ≤ p := hp.1
    by_cases hge : p ≤ a
    · let r := a % p
      have hr_lt_p : r < p := Nat.mod_lt a (by omega)
      have hr_lt_a : r < a := Nat.lt_of_lt_of_le hr_lt_p hge
      have hr_pos : 0 < r := by
        cases Nat.eq_zero_or_pos r with
        | inl hre => exact False.elim (hndvd (Nat.dvd_of_mod_eq_zero hre))
        | inr hpos => exact hpos
      have hndvd_r : ¬ (p ∣ r) := by
        rintro ⟨c, hc⟩
        cases c with
        | zero => omega
        | succ c => have : p * (c + 1) ≥ p := Nat.le_mul_of_pos_right p (by omega); omega
      have hdiv : (a / p) * p + r = a := by
        have h := Nat.div_add_mod a p
        rw [Nat.mul_comm] at h
        exact h
      obtain ⟨c, hc⟩ := hmul
      have hmul_r : p ∣ r * b := by
        let q := a / p
        have hdiv' : q * p + r = a := hdiv
        have hle : q * b ≤ c := by
          have h1 : p * (q * b) ≤ a * b := by
            have h2 : p * (q * b) = (q * p) * b := by
              rw [Nat.mul_comm p (q * b), Nat.mul_assoc, Nat.mul_comm b p, ← Nat.mul_assoc]
            rw [h2, ← hdiv']
            exact Nat.mul_le_mul_right b (Nat.le_add_right (q * p) r)
          rw [hc] at h1
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        refine ⟨c - q * b, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← hc]
        have h2 : p * (q * b) = (q * p) * b := by
          rw [Nat.mul_comm p (q * b), Nat.mul_assoc, Nat.mul_comm b p, ← Nat.mul_assoc]
        rw [h2, ← hdiv', Nat.add_mul, Nat.add_sub_cancel_left]
      exact ih r hr_lt_a p b hp hr_pos hndvd_r hmul_r
    · let q := p / a
      let r := p % a
      have hr_lt_a : r < a := Nat.mod_lt p ha_pos
      have hdiv : q * a + r = p := by
        have h := Nat.div_add_mod p a
        rw [Nat.mul_comm] at h
        exact h
      by_cases hrz : r = 0
      · have hdvd : a ∣ p := Nat.dvd_of_mod_eq_zero hrz
        cases hp.2 a hdvd with
        | inl ha1 =>
          rw [ha1, Nat.one_mul] at hmul
          exact hmul
        | inr hap => omega
      · have hr_pos : 0 < r := by omega
        have hndvd_r : ¬ (p ∣ r) := by
          rintro ⟨c, hc⟩
          cases c with
          | zero => omega
          | succ c => have : p * (c + 1) ≥ p := Nat.le_mul_of_pos_right p (by omega); omega
        obtain ⟨c, hc⟩ := hmul
        have hle : q * c ≤ b := by
          have h1 : p * (q * c) ≤ p * b := by
            have h2 : p * (q * c) = (q * a) * b := by
              rw [Nat.mul_comm p (q * c), Nat.mul_assoc, Nat.mul_comm c p, ← hc,
                  ← Nat.mul_assoc]
            rw [h2, ← hdiv]
            exact Nat.mul_le_mul_right b (Nat.le_add_right (q * a) r)
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have hmul_r : p ∣ r * b := by
          refine ⟨b - q * c, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have h2 : p * (q * c) = (q * a) * b := by
            rw [Nat.mul_comm p (q * c), Nat.mul_assoc, Nat.mul_comm c p, ← hc,
                ← Nat.mul_assoc]
          rw [h2, ← hdiv, Nat.add_mul, Nat.add_sub_cancel_left]
        exact ih r hr_lt_a p b hp hr_pos hndvd_r hmul_r

lemma prime_dvd_binom (p k : Nat) (hp : IsNatPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have hp_pos : 0 < p := by omega
  have heq : k * binom p k = p * binom (p - 1) (k - 1) := by
    have hp1 : (p - 1) + 1 = p := by omega
    have hk1 : (k - 1) + 1 = k := by omega
    have h := mul_binom_succ (p - 1) (k - 1)
    rw [hp1, hk1] at h
    exact h
  have hdvd : p ∣ k * binom p k := ⟨binom (p - 1) (k - 1), heq⟩
  have hndvd : ¬ (p ∣ k) := by
    rintro ⟨c, hc⟩
    cases c with
    | zero => omega
    | succ c => have : p * (c + 1) ≥ p := Nat.le_mul_of_pos_right p (by omega); omega
  exact euclid_lemma_aux k p (binom p k) hp hk0 hndvd hdvd

def sumRange (A : CRing) (f : Nat → A.carrier) : Nat → A.carrier
  | 0 => A.zero
  | n + 1 => A.add (sumRange A f n) (f n)

lemma sumRange_congr (A : CRing) {f g : Nat → A.carrier} (n : Nat)
    (h : ∀ k, k < n → f k = g k) : sumRange A f n = sumRange A g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show A.add (sumRange A f k) (f k) = A.add (sumRange A g k) (g k)
    rw [ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h k (Nat.lt_succ_self k)]

lemma sumRange_add (A : CRing) (f g : Nat → A.carrier) (n : Nat) :
    sumRange A (fun k => A.add (f k) (g k)) n = A.add (sumRange A f n) (sumRange A g n) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
    show A.add (sumRange A (fun m => A.add (f m) (g m)) k) (A.add (f k) (g k)) =
         A.add (A.add (sumRange A f k) (f k)) (A.add (sumRange A g k) (g k))
    rw [ih, A.add_assoc, ← A.add_assoc (sumRange A g k),
        A.add_comm (sumRange A g k) (f k), A.add_assoc (f k), ← A.add_assoc]

lemma sumRange_mul_left (A : CRing) (c : A.carrier) (f : Nat → A.carrier) (n : Nat) :
    A.mul c (sumRange A f n) = sumRange A (fun k => A.mul c (f k)) n := by
  induction n with
  | zero => exact cring_mul_zero A c
  | succ k ih =>
    show A.mul c (A.add (sumRange A f k) (f k)) =
         A.add (sumRange A (fun m => A.mul c (f m)) k) (A.mul c (f k))
    rw [A.left_distrib, ih]

lemma sumRange_zero (A : CRing) (n : Nat) :
    sumRange A (fun _ => A.zero) n = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show A.add (sumRange A (fun _ => A.zero) k) A.zero = A.zero
    rw [ih, A.zero_add]

lemma sumRange_shift_zero (A : CRing) (g : Nat → A.carrier) (m : Nat) :
    sumRange A g m =
    sumRange A (fun k => match k with | 0 => A.zero | k' + 1 => g k') (m + 1) := by
  induction m with
  | zero => exact (A.zero_add A.zero).symm
  | succ m ih =>
    show A.add (sumRange A g m) (g m) =
         A.add (sumRange A (fun k => match k with | 0 => A.zero | k' + 1 => g k') (m + 1)) (g m)
    rw [ih]

lemma binomial_theorem (A : CRing) (a b : A.carrier) (n : Nat) :
    ringPow A (A.add a b) n =
    sumRange A (fun k => A.mul (ringNatCast A (binom n k)) (A.mul (ringPow A a k) (ringPow A b (n - k)))) (n + 1) := by
  induction n with
  | zero =>
    show A.one = A.add A.zero (A.mul (A.add A.zero A.one) (A.mul A.one A.one))
    rw [A.zero_add, A.zero_add, A.one_mul, A.one_mul]
  | succ n ih =>
    let term : Nat → Nat → A.carrier :=
      fun m k => A.mul (ringNatCast A (binom m k)) (A.mul (ringPow A a k) (ringPow A b (m - k)))
    have hpow : ringPow A (A.add a b) (n + 1) =
        A.add (A.mul a (sumRange A (term n) (n + 1))) (A.mul b (sumRange A (term n) (n + 1))) := by
      show A.mul (ringPow A (A.add a b) n) (A.add a b) = _
      rw [ih, A.left_distrib, A.mul_comm _ a, A.mul_comm _ b]
    rw [hpow, sumRange_mul_left, sumRange_mul_left]
    have ha_shift : sumRange A (fun k => A.mul a (term n k)) (n + 1) =
        sumRange A (fun k => match k with
          | 0 => A.zero
          | k' + 1 => A.mul (ringNatCast A (binom n k')) (A.mul (ringPow A a (k' + 1)) (ringPow A b (n - k')))) (n + 2) := by
      rw [sumRange_shift_zero A (fun k => A.mul a (term n k)) (n + 1)]
      apply sumRange_congr
      intro k _
      cases k with
      | zero => rfl
      | succ k' =>
        show A.mul a (A.mul (ringNatCast A (binom n k')) (A.mul (ringPow A a k') (ringPow A b (n - k')))) =
             A.mul (ringNatCast A (binom n k')) (A.mul (A.mul (ringPow A a k') a) (ringPow A b (n - k')))
        rw [← A.mul_assoc, A.mul_comm a (ringNatCast A (binom n k')), A.mul_assoc,
            ← A.mul_assoc a (ringPow A a k'), A.mul_comm a (ringPow A a k')]
    have hb_extend : sumRange A (fun k => A.mul b (term n k)) (n + 1) =
        sumRange A (fun k => if k ≤ n then
          A.mul (ringNatCast A (binom n k)) (A.mul (ringPow A a k) (ringPow A b (n + 1 - k))) else A.zero) (n + 2) := by
      have hlast : sumRange A (fun k => if k ≤ n then
          A.mul (ringNatCast A (binom n k)) (A.mul (ringPow A a k) (ringPow A b (n + 1 - k))) else A.zero) (n + 2) =
          sumRange A (fun k => if k ≤ n then
          A.mul (ringNatCast A (binom n k)) (A.mul (ringPow A a k) (ringPow A b (n + 1 - k))) else A.zero) (n + 1) := by
        show A.add (sumRange A _ (n + 1)) (if n + 1 ≤ n then _ else A.zero) = _
        simp only [Nat.not_succ_le_self, ite_false, cring_add_zero]
      rw [hlast]
      apply sumRange_congr
      intro k hk
      have hle : k ≤ n := by omega
      simp only [hle, ite_true]
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      show A.mul b (A.mul (ringNatCast A (binom n k)) (A.mul (ringPow A a k) (ringPow A b (n - k)))) =
           A.mul (ringNatCast A (binom n k)) (A.mul (ringPow A a k) (A.mul (ringPow A b (n - k)) b))
      rw [← A.mul_assoc, A.mul_comm b (ringNatCast A (binom n k)), A.mul_assoc,
          A.mul_comm b (A.mul (ringPow A a k) (ringPow A b (n - k))), ← A.mul_assoc (ringPow A a k)]
    rw [ha_shift, hb_extend, ← sumRange_add]
    apply sumRange_congr
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.zero_le, ite_true, A.zero_add]
      have hbn : binom n 0 = 1 := by cases n <;> rfl
      have hbn1 : binom (n + 1) 0 = 1 := rfl
      show A.mul (ringNatCast A (binom n 0)) (A.mul (ringPow A a 0) (ringPow A b (n + 1 - 0))) =
           A.mul (ringNatCast A (binom (n + 1) 0)) (A.mul (ringPow A a 0) (ringPow A b (n + 1 - 0)))
      rw [hbn, hbn1]
    | succ k' =>
      by_cases hkn : k' + 1 ≤ n
      · simp only [hkn, ite_true]
        have hbin : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
        have hsub : n + 1 - (k' + 1) = n - k' := by omega
        rw [hbin, hsub, ringNatCast_add, cring_right_distrib]
      · have hk_eq : k' = n := by omega
        rw [hk_eq]
        simp only [Nat.not_succ_le_self, ite_false, cring_add_zero]
        have hbin : binom (n + 1) (n + 1) = 1 := binom_self (n + 1)
        have hbin_n : binom n n = 1 := binom_self n
        have hsub1 : (n + 1) - (n + 1) = 0 := Nat.sub_self (n + 1)
        have hsub2 : n - n = 0 := Nat.sub_self n
        rw [hbin, hbin_n, hsub1, hsub2]

lemma freshmans_dream (A : CRing) (a b : A.carrier) (p : Nat) (hp : IsNatPrime p)
    (hchar : ringNatCast A p = A.zero) :
    ringPow A (A.add a b) p = A.add (ringPow A a p) (ringPow A b p) := by
  rw [binomial_theorem]
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  have hzero_mid : ∀ k : Nat, 0 < k → k < p →
      A.mul (ringNatCast A (binom p k)) (A.mul (ringPow A a k) (ringPow A b (p - k))) = A.zero := by
    intro k hk0 hkp
    obtain ⟨m, hm⟩ := prime_dvd_binom p k hp hk0 hkp
    rw [hm, Nat.mul_comm, ringNatCast_mul, hchar, cring_mul_zero, cring_zero_mul]
  have hcongr : sumRange A (fun k => A.mul (ringNatCast A (binom p k)) (A.mul (ringPow A a k) (ringPow A b (p - k)))) (p + 1) =
      sumRange A (fun k => if k = 0 then ringPow A b p else if k = p then ringPow A a p else A.zero) (p + 1) := by
    apply sumRange_congr
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0]
      simp only [ite_true]
      have hsub : p - 0 = p := by omega
      have hbin : binom p 0 = 1 := by cases p <;> rfl
      have h1 : ringNatCast A 1 = A.one := A.zero_add A.one
      show A.mul (ringNatCast A (binom p 0)) (A.mul A.one (ringPow A b (p - 0))) = ringPow A b p
      rw [hbin, h1, A.one_mul, A.one_mul, hsub]
    · by_cases hkp : k = p
      · rw [hkp]
        have hne : p ≠ 0 := by omega
        simp only [hne, ite_false, ite_true]
        have hsub : p - p = 0 := Nat.sub_self p
        have hbin : binom p p = 1 := binom_self p
        have h1 : ringNatCast A 1 = A.one := A.zero_add A.one
        show A.mul (ringNatCast A (binom p p)) (A.mul (ringPow A a p) (ringPow A b (p - p))) = ringPow A a p
        rw [hbin, h1, A.one_mul, hsub]
        exact cring_mul_one A _
      · simp only [hk0, hkp, ite_false]
        exact hzero_mid k (by omega) (by omega)
  rw [hcongr]
  show A.add (sumRange A (fun k => if k = 0 then ringPow A b p else if k = p then ringPow A a p else A.zero) p)
             (if p = 0 then ringPow A b p else if p = p then ringPow A a p else A.zero) =
       A.add (ringPow A a p) (ringPow A b p)
  have hne : p ≠ 0 := by omega
  simp only [hne, ite_false, ite_true]
  have hsum_b : sumRange A (fun k => if k = 0 then ringPow A b p else if k = p then ringPow A a p else A.zero) p =
      ringPow A b p := by
    have hsplit : p = (p - 1) + 1 := by omega
    have hcongr2 : sumRange A (fun k => if k = 0 then ringPow A b p else if k = p then ringPow A a p else A.zero) p =
        sumRange A (fun k => if k = 0 then ringPow A b p else A.zero) p := by
      apply sumRange_congr
      intro k hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hkp : k ≠ p := by omega
        simp [hk0, hkp]
    rw [hcongr2]
    clear hcongr2 hcongr hzero_mid hne
    induction p with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero =>
        show A.add A.zero (ringPow A b 1) = ringPow A b 1
        exact A.zero_add _
      | succ m =>
        have hsub : sumRange A (fun k => if k = 0 then ringPow A b (m + 2) else A.zero) (m + 2) =
            A.add (sumRange A (fun k => if k = 0 then ringPow A b (m + 2) else A.zero) (m + 1)) A.zero := rfl
        rw [hsub, cring_add_zero]
        -- sumRange up to m+1 is ringPow A b (m+2)
        have hgeneral : ∀ t : Nat, ∀ c : A.carrier,
            sumRange A (fun k => if k = 0 then c else A.zero) (t + 1) = c := by
          intro t c
          induction t with
          | zero => exact A.zero_add c
          | succ s ihs =>
            show A.add (sumRange A (fun k => if k = 0 then c else A.zero) (s + 1)) A.zero = c
            rw [cring_add_zero, ihs]
        exact hgeneral m _
  rw [hsum_b, A.add_comm]

lemma quotMk_eq_zero_mem {A : CRing} (I : Ideal A) (a : A.carrier)
    (h : Quot.mk (idealRel A I) a = (QuotRing A I).zero) : I.mem a := by
  let f : (QuotRing A I).carrier → Prop :=
    Quot.lift I.mem (fun x y hxy => by
      apply propext
      constructor
      · intro hx
        have hsub := ideal_sub_mem I hx hxy
        rw [cring_neg_add, cring_neg_neg, ← A.add_assoc x (A.neg x),
            cring_add_right_neg, A.zero_add] at hsub
        exact hsub
      · intro hy
        have hadd := I.add_mem hxy hy
        rw [A.add_assoc, A.add_left_neg, cring_add_zero] at hadd
        exact hadd)
  have hfa : f (Quot.mk (idealRel A I) a) = f (QuotRing A I).zero := congrArg f h
  have hz : f (QuotRing A I).zero := I.zero_mem
  rw [← hfa] at hz
  exact hz

lemma alphaPRing_not_isReduced (p : Nat) (F : FieldData) (hp : IsNatPrime p) :
    ¬ IsReduced (alphaPRing F p) := by
  intro hred
  have hp2 : 2 ≤ p := hp.1
  let P := Poly F.toCRing
  let I := principalIdeal P (ringPow P (polyX F.toCRing) p)
  let tbar : (alphaPRing F p).carrier := Quot.mk (idealRel P I) (polyX F.toCRing)
  have hpow : ringPow (alphaPRing F p) tbar p = (alphaPRing F p).zero := by
    have heq : ringPow (alphaPRing F p) tbar p = (quotMkHom P I).toFun (ringPow P (polyX F.toCRing) p) :=
      (hom_map_pow (quotMkHom P I) (polyX F.toCRing) p).symm
    rw [heq]
    exact Quot.sound (by
      show I.mem (P.add (ringPow P (polyX F.toCRing) p) (P.neg P.zero))
      rw [cring_neg_zero, cring_add_zero]
      exact ⟨P.one, (P.one_mul _).symm⟩)
  have htz : tbar = (alphaPRing F p).zero := hred tbar p hpow
  have hrel : I.mem (polyX F.toCRing) := quotMk_eq_zero_mem I (polyX F.toCRing) htz
  obtain ⟨r, hr⟩ := hrel
  have hcoeff := congrArg (fun f => polyCoeff F.toCRing f 1) hr
  have h1 : polyCoeff F.toCRing (polyX F.toCRing) 1 = F.one := rfl
  have h0 : polyCoeff F.toCRing (P.mul r (ringPow P (polyX F.toCRing) p)) 1 = F.zero :=
    polyCoeff_mul_X_pow_lt F.toCRing r p 1 (by omega)
  rw [h1, h0] at hcoeff
  exact F.one_ne_zero hcoeff

lemma alphaPRing_krullDimEq_zero (p : Nat) (F : FieldData) (hp : IsNatPrime p) :
    hasKrullDimEq (alphaPRing F p) 0 := by
  have hp2 : 2 ≤ p := hp.1
  let P := Poly F.toCRing
  let Ip := principalIdeal P (ringPow P (polyX F.toCRing) p)
  have hdomF := field_isIntegralDomain F
  let π := quotMkHom P Ip
  let pX := specMap (polyEvalHom F.toCRing F.zero) (zeroPrimeIdeal F.toCRing hdomF)
  have hpX_sub : ∀ f, Ip.mem f → pX.toIdeal.mem f := by
    rintro f ⟨r, rfl⟩
    show (polyEvalHom F.toCRing F.zero).toFun (P.mul r (ringPow P (polyX F.toCRing) p)) = F.zero
    rw [(polyEvalHom F.toCRing F.zero).map_mul, hom_map_pow]
    have hx0 : (polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing) = F.zero := by
      show F.add F.zero (F.mul F.zero (F.add F.one (F.mul F.zero F.zero))) = F.zero
      rw [cring_zero_mul, F.zero_add]
    rw [hx0, ringPow_zero_base F.toCRing p (by omega), cring_mul_zero]
  let q0 := liftPrimeQuot P Ip pX hpX_sub
  have huniq : ∀ q : PrimeIdeal (QuotRing P Ip), specMap π q = pX := by
    intro q
    apply primeIdeal_ext
    intro f
    constructor
    · intro hfq
      let a0 := (polyEvalHom F.toCRing F.zero).toFun f
      have hdiff : (kerIdeal (polyEvalHom F.toCRing F.zero)).mem
          (P.add f (P.neg ((polyCHom F.toCRing).toFun a0))) := by
        show (polyEvalHom F.toCRing F.zero).toFun (P.add f (P.neg ((polyCHom F.toCRing).toFun a0))) = F.zero
        rw [(polyEvalHom F.toCRing F.zero).map_add, hom_map_neg]
        have hc0 : (polyEvalHom F.toCRing F.zero).toFun ((polyCHom F.toCRing).toFun a0) = a0 := by
          show F.add a0 (F.mul F.zero F.zero) = a0
          rw [cring_zero_mul, cring_add_zero]
        rw [hc0, cring_add_right_neg]
      obtain ⟨r, hr⟩ := (ker_polyEvalZero_eq_principal_X F _).mpr hdiff
      have hx_in_spec : (specMap π q).toIdeal.mem (polyX F.toCRing) := by
        apply primeIdeal_pow_mem (specMap π q) p
        show q.toIdeal.mem (π.toFun (ringPow P (polyX F.toCRing) p))
        have hz : π.toFun (ringPow P (polyX F.toCRing) p) = (QuotRing P Ip).zero := Quot.sound (by
          show Ip.mem (P.add (ringPow P (polyX F.toCRing) p) (P.neg P.zero))
          rw [cring_neg_zero, cring_add_zero]
          exact ⟨P.one, (P.one_mul _).symm⟩)
        rw [hz]
        exact q.toIdeal.zero_mem
      have hdiff_mem : (specMap π q).toIdeal.mem (P.add f (P.neg ((polyCHom F.toCRing).toFun a0))) := by
        rw [hr]
        exact (specMap π q).toIdeal.mul_mem_left r hx_in_spec
      have hc_mem : (specMap π q).toIdeal.mem ((polyCHom F.toCRing).toFun a0) := by
        have hadd := ideal_sub_mem (specMap π q).toIdeal hfq hdiff_mem
        rw [cring_neg_add, cring_neg_neg, ← P.add_assoc f (P.neg f),
            cring_add_right_neg, P.zero_add] at hadd
        exact hadd
      by_cases ha0 : a0 = F.zero
      · exact ha0
      · have h1 : (specMap π q).toIdeal.mem P.one := by
          have hinv : P.mul ((polyCHom F.toCRing).toFun (F.inv a0)) ((polyCHom F.toCRing).toFun a0) = P.one := by
            rw [← (polyCHom F.toCRing).map_mul, F.mul_comm, F.mul_inv_cancel a0 ha0, (polyCHom F.toCRing).map_one]
          rw [← hinv]
          exact (specMap π q).toIdeal.mul_mem_left _ hc_mem
        exact False.elim ((specMap π q).one_not_mem h1)
    · intro hfpX
      obtain ⟨r, hr⟩ := (ker_polyEvalZero_eq_principal_X F f).mpr hfpX
      rw [hr]
      apply (specMap π q).toIdeal.mul_mem_left r
      apply primeIdeal_pow_mem (specMap π q) p
      show q.toIdeal.mem (π.toFun (ringPow P (polyX F.toCRing) p))
      have hz : π.toFun (ringPow P (polyX F.toCRing) p) = (QuotRing P Ip).zero := Quot.sound (by
        show Ip.mem (P.add (ringPow P (polyX F.toCRing) p) (P.neg P.zero))
        rw [cring_neg_zero, cring_add_zero]
        exact ⟨P.one, (P.one_mul _).symm⟩)
      rw [hz]
      exact q.toIdeal.zero_mem
  show hasKrullDimEq (QuotRing P Ip) 0
  constructor
  · refine ⟨fun _ => q0, ?_⟩
    intro i j hij
    omega
  · rintro ⟨c, hc⟩
    have h01 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have hq0 := specMap_surj_inj π (quotMkHom_surj P Ip) (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)
      (by rw [huniq, huniq])
    rcases h01 with ⟨_, x, hx1, hx0⟩
    rw [hq0] at hx0
    exact hx0 hx1

lemma pillar4 : Pillar4NonSmoothAlphaP := by
  intro p F hp hchar
  let P := Poly F.toCRing
  let Ip := principalIdeal P (ringPow P (polyX F.toCRing) p)
  have hnotred : ¬ IsReduced (alphaPRing F p) := alphaPRing_not_isReduced p F hp
  have hdim0 : hasKrullDimEq (alphaPRing F p) 0 := alphaPRing_krullDimEq_zero p F hp
  refine ⟨hnotred, ?_, ?_, hdim0, ?_⟩
  · -- (b) (tbar + sbar)^p = 0 in alphaPProdRing F p
    dsimp only [alphaPProdRing, alphaPComulGen, alphaPRing]
    let PS := Poly (QuotRing P Ip)
    let IpS := principalIdeal PS (ringPow PS (polyX (QuotRing P Ip)) p)
    let πS := quotMkHom P Ip
    let πR := quotMkHom PS IpS
    let tbar : (QuotRing PS IpS).carrier := πR.toFun ((polyCHom (QuotRing P Ip)).toFun (πS.toFun (polyX F.toCRing)))
    let sbar : (QuotRing PS IpS).carrier := πR.toFun (polyX (QuotRing P Ip))
    have hpow_t : ringPow (QuotRing PS IpS) tbar p = (QuotRing PS IpS).zero := by
      have h1 : ringPow (QuotRing P Ip) (πS.toFun (polyX F.toCRing)) p = (QuotRing P Ip).zero := by
        rw [← hom_map_pow πS]
        exact Quot.sound (by
          show Ip.mem (P.add (ringPow P (polyX F.toCRing) p) (P.neg P.zero))
          rw [cring_neg_zero, cring_add_zero]
          exact ⟨P.one, (P.one_mul _).symm⟩)
      have h2 : ringPow (QuotRing PS IpS) tbar p =
          πR.toFun ((polyCHom (QuotRing P Ip)).toFun (ringPow (QuotRing P Ip) (πS.toFun (polyX F.toCRing)) p)) := by
        show ringPow (QuotRing PS IpS) (πR.toFun ((polyCHom (QuotRing P Ip)).toFun (πS.toFun (polyX F.toCRing)))) p = _
        rw [← hom_map_pow πR, ← hom_map_pow (polyCHom (QuotRing P Ip))]
      rw [h2, h1, hom_map_zero, hom_map_zero]
    have hpow_s : ringPow (QuotRing PS IpS) sbar p = (QuotRing PS IpS).zero := by
      show ringPow (QuotRing PS IpS) (πR.toFun (polyX (QuotRing P Ip))) p = (QuotRing PS IpS).zero
      rw [← hom_map_pow πR]
      exact Quot.sound (by
        show IpS.mem (PS.add (ringPow PS (polyX (QuotRing P Ip)) p) (PS.neg PS.zero))
        rw [cring_neg_zero, cring_add_zero]
        exact ⟨PS.one, (PS.one_mul _).symm⟩)
    have hchar_R : ringNatCast (QuotRing PS IpS) p = (QuotRing PS IpS).zero := by
      let φ := compHom πR (compHom (polyCHom (QuotRing P Ip)) (compHom πS (polyCHom F.toCRing)))
      rw [← hom_map_natCast φ p, hchar, hom_map_zero]
    show ringPow (QuotRing PS IpS) ((QuotRing PS IpS).add tbar sbar) p = (QuotRing PS IpS).zero
    rw [freshmans_dream (QuotRing PS IpS) tbar sbar p hp hchar_R, hpow_t, hpow_s, (QuotRing PS IpS).zero_add]
  · -- (c) ¬ IsReduced (QuotRing (Poly F) (kerIdeal (alphaPOrbitZero F p)))
    have hsurj : ∀ x : (alphaPRing F p).carrier, ∃ f : P.carrier, (alphaPOrbitZero F p).toFun f = x :=
      quotMkHom_surj P Ip
    rw [isReduced_of_ker_eq_and_surj (kerIdeal (alphaPOrbitZero F p)) (alphaPOrbitZero F p)
        (fun _ => Iff.rfl) hsurj]
    exact hnotred
  · -- (d2) hasKrullDimEq (QuotRing (Poly F) (kerIdeal (alphaPOrbitZero F p))) 0
    have hsurj : ∀ x : (alphaPRing F p).carrier, ∃ f : P.carrier, (alphaPOrbitZero F p).toFun f = x :=
      quotMkHom_surj P Ip
    rw [krullDimEq_of_ker_eq_and_surj (kerIdeal (alphaPOrbitZero F p)) (alphaPOrbitZero F p)
        (fun _ => Iff.rfl) hsurj 0]
    exact hdim0

end OMA.P_mo_503616

theorem OMA.solution : type_of% @OMA.S_mo_503616.main := by
  exact ⟨OMA.P_mo_503616.pillar1, OMA.P_mo_503616.pillar2,
         OMA.P_mo_503616.pillar3, OMA.P_mo_503616.pillar4⟩
