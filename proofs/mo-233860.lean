import OMAStatements.S_mo_233860

open OMA.S_mo_233860

namespace OMA.P_mo_233860

section RingHelpers

variable (k : CommRing)

lemma cr_add_zero (a : k.carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

lemma cr_add_right_neg (a : k.carrier) : k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

lemma cr_neg_add (a b : k.carrier) : k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  have hs : k.add (k.add (k.neg a) (k.neg b)) (k.add a b) = k.zero := by
    rw [k.add_assoc, ← k.add_assoc (k.neg b), k.add_comm (k.neg b) a, k.add_assoc a,
      k.add_left_neg, cr_add_zero, k.add_left_neg]
  have h1 := congrArg (fun z => k.add (k.neg (k.add a b)) z) hs
  rw [k.add_comm (k.neg (k.add a b)) (k.add _ _), k.add_assoc, k.add_comm (k.add a b),
    k.add_left_neg, cr_add_zero, cr_add_zero] at h1
  exact h1.symm

lemma cr_neg_neg (a : k.carrier) : k.neg (k.neg a) = a := by
  have h1 := congrArg (fun z => k.add z a) (k.add_left_neg (k.neg a))
  rw [k.add_assoc, k.add_left_neg, cr_add_zero, k.zero_add] at h1
  exact h1

lemma cr_neg_zero : k.neg k.zero = k.zero := by
  have h := k.add_left_neg k.zero
  rw [cr_add_zero] at h
  exact h

lemma cr_mul_one (a : k.carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

lemma cr_right_distrib (a b c : k.carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

lemma cr_mul_zero (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
  exact h1

lemma cr_zero_mul (a : k.carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, cr_mul_zero]

lemma cr_mul_neg_left (a b : k.carrier) : k.mul (k.neg a) b = k.neg (k.mul a b) := by
  have hsum : k.add (k.mul (k.neg a) b) (k.mul a b) = k.zero := by
    rw [← cr_right_distrib, k.add_left_neg, cr_zero_mul]
  have h1 := congrArg (fun z => k.add z (k.neg (k.mul a b))) hsum
  rw [k.add_assoc, cr_add_right_neg, cr_add_zero, k.zero_add] at h1
  exact h1

lemma cr_mul_neg_right (a b : k.carrier) : k.mul a (k.neg b) = k.neg (k.mul a b) := by
  rw [k.mul_comm, cr_mul_neg_left, k.mul_comm]

lemma cr_add_neg_eq_zero {a b : k.carrier} : k.add a (k.neg b) = k.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => k.add z b) h
    rw [k.add_assoc, k.add_left_neg, cr_add_zero, k.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact cr_add_right_neg k a

lemma cr_eq_neg_of_add_eq_zero {a b : k.carrier} (h : k.add a b = k.zero) : a = k.neg b := by
  have h1 := congrArg (fun z => k.add z (k.neg b)) h
  rw [k.add_assoc, cr_add_right_neg, cr_add_zero, k.zero_add] at h1
  exact h1

lemma cr_add_cancel_self {a : k.carrier} (h : k.add a a = a) : a = k.zero := by
  have h1 := congrArg (fun z => k.add (k.neg a) z) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
  exact h1

lemma cr_add_add_swap (a b c d : k.carrier) :
    k.add (k.add a b) (k.add c d) = k.add (k.add a c) (k.add b d) := by
  rw [k.add_assoc, ← k.add_assoc b, k.add_comm b c, k.add_assoc c, ← k.add_assoc]

lemma cr_add_neg_cancel_pair (a b : k.carrier) :
    k.add (k.add a b) (k.add (k.neg a) (k.neg b)) = k.zero := by
  rw [cr_add_add_swap, cr_add_right_neg, cr_add_right_neg, k.zero_add]

lemma cr_intCast_add_one (c : Int) : intCast k (c + 1) = k.add (intCast k c) k.one := by
  cases c with
  | ofNat n =>
    change natCast k (n + 1) = k.add (natCast k n) k.one
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change k.zero = k.add (k.neg (k.add k.zero k.one)) k.one
      rw [k.zero_add, k.add_left_neg]
    | succ m =>
      have h : (Int.negSucc (m + 1) + 1 : Int) = Int.negSucc m := by omega
      rw [h]
      change k.neg (natCast k (m + 1)) = k.add (k.neg (k.add (natCast k (m + 1)) k.one)) k.one
      rw [cr_neg_add, k.add_assoc, k.add_left_neg, cr_add_zero]

lemma cr_intCast_sub_one (c : Int) : intCast k (c - 1) = k.add (intCast k c) (k.neg k.one) := by
  have h := cr_intCast_add_one k (c - 1)
  have h1 : (c - 1) + 1 = c := by omega
  rw [h1] at h
  have h2 := congrArg (fun z => k.add z (k.neg k.one)) h
  rw [k.add_assoc, cr_add_right_neg, cr_add_zero] at h2
  exact h2.symm

end RingHelpers

section LieHelpers

lemma lieForm_zero {k : CommRing} {g : LieAlg k} (φ : LieLinearForm g) :
    φ.toFun g.zero = k.zero := by
  have h : k.add (φ.toFun g.zero) (φ.toFun g.zero) = φ.toFun g.zero := by
    rw [← φ.map_add, g.zero_add]
  exact cr_add_cancel_self k h

lemma lieForm_neg {k : CommRing} {g : LieAlg k} (φ : LieLinearForm g) (x : g.carrier) :
    φ.toFun (g.neg x) = k.neg (φ.toFun x) := by
  have hsum : k.add (φ.toFun (g.neg x)) (φ.toFun x) = k.zero := by
    rw [← φ.map_add, g.add_left_neg, lieForm_zero]
  exact cr_eq_neg_of_add_eq_zero k hsum

lemma lie_add_zero {k : CommRing} (g : LieAlg k) (a : g.carrier) : g.add a g.zero = a := by
  rw [g.add_comm, g.zero_add]

lemma lie_eq_neg_of_add_eq_zero {k : CommRing} (g : LieAlg k) {a b : g.carrier}
    (h : g.add a b = g.zero) : a = g.neg b := by
  have h1 := congrArg (fun z => g.add z (g.neg b)) h
  rw [g.add_assoc, g.add_comm b (g.neg b), g.add_left_neg, lie_add_zero, g.zero_add] at h1
  exact h1

lemma lie_bracket_antisymm {k : CommRing} (g : LieAlg k) (a b : g.carrier) :
    g.bracket a b = g.neg (g.bracket b a) := by
  have h0 : g.bracket (g.add a b) (g.add a b) = g.zero := g.bracket_self (g.add a b)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
    g.bracket_self, g.bracket_self, g.zero_add, lie_add_zero] at h0
  exact lie_eq_neg_of_add_eq_zero g h0

lemma ce2_antisymm {k : CommRing} {g : LieAlg k} (ω : CE2Cocycle g) (a b : g.carrier) :
    ω.toFun a b = k.neg (ω.toFun b a) := by
  have h0 : ω.toFun (g.add a b) (g.add a b) = k.zero := ω.alt (g.add a b)
  rw [ω.map_add_left, ω.map_add_right, ω.map_add_right,
    ω.alt, ω.alt, k.zero_add, cr_add_zero] at h0
  exact cr_eq_neg_of_add_eq_zero k h0

end LieHelpers

section AssocHelpers

variable {k : CommRing} (A : AssocAlg k)

lemma aa_add_zero (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma aa_add_right_neg (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma aa_neg_add (a b : A.carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
      A.add_left_neg, aa_add_zero, A.add_left_neg]
  have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
  rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
    A.add_left_neg, aa_add_zero, aa_add_zero] at h1
  exact h1.symm

lemma aa_mul_zero (a : A.carrier) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul a A.zero)) z) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

lemma aa_zero_mul (a : A.carrier) : A.mul A.zero a = A.zero := by
  have h : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul A.zero a)) z) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

lemma aa_mul_neg_left (a b : A.carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  have hsum : A.add (A.mul (A.neg a) b) (A.mul a b) = A.zero := by
    rw [← A.right_distrib, A.add_left_neg, aa_zero_mul]
  have h1 := congrArg (fun z => A.add z (A.neg (A.mul a b))) hsum
  rw [A.add_assoc, aa_add_right_neg, aa_add_zero, A.zero_add] at h1
  exact h1

lemma aa_mul_neg_right (a b : A.carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  have hsum : A.add (A.mul a (A.neg b)) (A.mul a b) = A.zero := by
    rw [← A.left_distrib, A.add_left_neg, aa_mul_zero]
  have h1 := congrArg (fun z => A.add z (A.neg (A.mul a b))) hsum
  rw [A.add_assoc, aa_add_right_neg, aa_add_zero, A.zero_add] at h1
  exact h1

lemma aa_bracket_mul_right (d u v : A.carrier) :
    A.add (A.mul d (A.mul u v)) (A.neg (A.mul (A.mul u v) d)) =
      A.add (A.mul (A.add (A.mul d u) (A.neg (A.mul u d))) v)
            (A.mul u (A.add (A.mul d v) (A.neg (A.mul v d)))) := by
  rw [A.right_distrib, A.left_distrib, aa_mul_neg_left, aa_mul_neg_right,
    A.mul_assoc, A.mul_assoc, A.mul_assoc,
    A.add_assoc (A.mul d (A.mul u v)), ← A.add_assoc (A.neg (A.mul u (A.mul d v))),
    A.add_left_neg, A.zero_add]

lemma aa_algPow_comm_self (d : A.carrier) (n : Nat) :
    A.mul d (algPow A d n) = A.mul (algPow A d n) d := by
  induction n with
  | zero =>
    change A.mul d A.one = A.mul A.one d
    rw [A.mul_one, A.one_mul]
  | succ m ih =>
    change A.mul d (A.mul (algPow A d m) d) = A.mul (A.mul (algPow A d m) d) d
    rw [← A.mul_assoc, ih]

lemma weyl_bracket_pow_x (x d : A.carrier)
    (hdx : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) (m : Nat) :
    A.add (A.mul d (algPow A x (m + 1))) (A.neg (A.mul (algPow A x (m + 1)) d)) =
      A.smul (natCast k (m + 1)) (algPow A x m) := by
  induction m with
  | zero =>
    change A.add (A.mul d (A.mul A.one x)) (A.neg (A.mul (A.mul A.one x) d)) =
      A.smul (k.add k.zero k.one) A.one
    rw [A.one_mul, hdx, k.zero_add, A.one_smul]
  | succ p ih =>
    change A.add (A.mul d (A.mul (algPow A x (p + 1)) x))
      (A.neg (A.mul (A.mul (algPow A x (p + 1)) x) d)) =
      A.smul (k.add (natCast k (p + 1)) k.one) (algPow A x (p + 1))
    have hpow : A.mul (algPow A x p) x = algPow A x (p + 1) := rfl
    rw [aa_bracket_mul_right A d (algPow A x (p + 1)) x, ih, hdx,
      A.smul_mul, A.mul_one, hpow, A.add_smul, A.one_smul]

end AssocHelpers

section IntSumHelpers

variable (k : CommRing)

lemma intSum_all_zero (lo : Int) (n : Nat) (f : Int → k.carrier)
    (hf : ∀ i : Nat, i < n → f (lo + (i : Int)) = k.zero) :
    intSum k lo n f = k.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show k.add (intSum k lo m f) (f (lo + (m : Int))) = k.zero
    rw [ih (fun i hi => hf i (by omega)), hf m (by omega), k.zero_add]

lemma intSum_congr (lo : Int) (n : Nat) (f g : Int → k.carrier)
    (h : ∀ i : Nat, i < n → f (lo + (i : Int)) = g (lo + (i : Int))) :
    intSum k lo n f = intSum k lo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show k.add (intSum k lo m f) (f (lo + (m : Int))) =
      k.add (intSum k lo m g) (g (lo + (m : Int)))
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

lemma intSum_add (lo : Int) (n : Nat) (f g : Int → k.carrier) :
    intSum k lo n (fun x => k.add (f x) (g x)) =
      k.add (intSum k lo n f) (intSum k lo n g) := by
  induction n with
  | zero =>
    show k.zero = k.add k.zero k.zero
    rw [k.zero_add]
  | succ m ih =>
    show k.add (intSum k lo m (fun x => k.add (f x) (g x)))
      (k.add (f (lo + (m : Int))) (g (lo + (m : Int)))) =
      k.add (k.add (intSum k lo m f) (f (lo + (m : Int))))
            (k.add (intSum k lo m g) (g (lo + (m : Int))))
    rw [ih, cr_add_add_swap]

lemma intSum_neg (lo : Int) (n : Nat) (f : Int → k.carrier) :
    intSum k lo n (fun x => k.neg (f x)) = k.neg (intSum k lo n f) := by
  induction n with
  | zero =>
    show k.zero = k.neg k.zero
    exact (cr_neg_zero k).symm
  | succ m ih =>
    show k.add (intSum k lo m (fun x => k.neg (f x))) (k.neg (f (lo + (m : Int)))) =
      k.neg (k.add (intSum k lo m f) (f (lo + (m : Int))))
    rw [ih, cr_neg_add]

lemma intSum_mul_left (c : k.carrier) (lo : Int) (n : Nat) (f : Int → k.carrier) :
    intSum k lo n (fun x => k.mul c (f x)) = k.mul c (intSum k lo n f) := by
  induction n with
  | zero =>
    show k.zero = k.mul c k.zero
    exact (cr_mul_zero k c).symm
  | succ m ih =>
    show k.add (intSum k lo m (fun x => k.mul c (f x))) (k.mul c (f (lo + (m : Int)))) =
      k.mul c (k.add (intSum k lo m f) (f (lo + (m : Int))))
    rw [ih, k.left_distrib]

lemma intSum_mul_right (c : k.carrier) (lo : Int) (n : Nat) (f : Int → k.carrier) :
    intSum k lo n (fun x => k.mul (f x) c) = k.mul (intSum k lo n f) c := by
  induction n with
  | zero =>
    show k.zero = k.mul k.zero c
    exact (cr_zero_mul k c).symm
  | succ m ih =>
    show k.add (intSum k lo m (fun x => k.mul (f x) c)) (k.mul (f (lo + (m : Int))) c) =
      k.mul (k.add (intSum k lo m f) (f (lo + (m : Int)))) c
    rw [ih, cr_right_distrib]

lemma intSum_comm (lo1 : Int) (n1 : Nat) (lo2 : Int) (n2 : Nat) (f : Int → Int → k.carrier) :
    intSum k lo1 n1 (fun i => intSum k lo2 n2 (fun j => f i j)) =
      intSum k lo2 n2 (fun j => intSum k lo1 n1 (fun i => f i j)) := by
  induction n1 with
  | zero =>
    show k.zero = intSum k lo2 n2 (fun _ => k.zero)
    exact (intSum_all_zero k lo2 n2 (fun _ => k.zero) (fun _ _ => rfl)).symm
  | succ m ih =>
    show k.add (intSum k lo1 m (fun i => intSum k lo2 n2 (fun j => f i j)))
      (intSum k lo2 n2 (fun j => f (lo1 + (m : Int)) j)) =
      intSum k lo2 n2 (fun j => k.add (intSum k lo1 m (fun i => f i j)) (f (lo1 + (m : Int)) j))
    rw [ih, ← intSum_add]

lemma intSum_split (lo : Int) (m n : Nat) (f : Int → k.carrier) :
    intSum k lo (m + n) f = k.add (intSum k lo m f) (intSum k (lo + (m : Int)) n f) := by
  induction n with
  | zero =>
    show intSum k lo m f = k.add (intSum k lo m f) k.zero
    exact (cr_add_zero k (intSum k lo m f)).symm
  | succ p ih =>
    show k.add (intSum k lo (m + p) f) (f (lo + ((m + p : Nat) : Int))) =
      k.add (intSum k lo m f) (k.add (intSum k (lo + (m : Int)) p f) (f (lo + (m : Int) + (p : Int))))
    have hidx : lo + ((m + p : Nat) : Int) = lo + (m : Int) + (p : Int) := by omega
    rw [ih, hidx, k.add_assoc]

lemma intSum_extend_left (lo1 lo2 : Int) (n1 n2 : Nat)
    (hle : lo2 ≤ lo1) (hhi : lo1 + (n1 : Int) ≤ lo2 + (n2 : Int))
    (f : Int → k.carrier)
    (hf : ∀ x : Int, lo2 ≤ x → x < lo2 + (n2 : Int) →
      (x < lo1 ∨ lo1 + (n1 : Int) ≤ x) → f x = k.zero) :
    intSum k lo1 n1 f = intSum k lo2 n2 f := by
  let d1 : Nat := (lo1 - lo2).toNat
  let d2 : Nat := (lo2 + (n2 : Int) - (lo1 + (n1 : Int))).toNat
  have hn : n2 = d1 + (n1 + d2) := by omega
  have hlo : lo2 + (d1 : Int) = lo1 := by omega
  rw [hn, intSum_split, intSum_split, hlo]
  have h1 : intSum k lo2 d1 f = k.zero := by
    apply intSum_all_zero
    intro i hi
    exact hf (lo2 + (i : Int)) (by omega) (by omega) (Or.inl (by omega))
  have h2 : intSum k (lo1 + (n1 : Int)) d2 f = k.zero := by
    apply intSum_all_zero
    intro i hi
    exact hf (lo1 + (n1 : Int) + (i : Int)) (by omega) (by omega) (Or.inr (by omega))
  rw [h1, h2, cr_add_zero, k.zero_add]

end IntSumHelpers

section MainParts

lemma commLie_map_add {k : CommRing} {A : AssocAlg k} (φ : LieLinearForm (commutatorLie A))
    (x y : A.carrier) : φ.toFun (A.add x y) = k.add (φ.toFun x) (φ.toFun y) :=
  φ.map_add x y

lemma commLie_map_neg {k : CommRing} {A : AssocAlg k} (φ : LieLinearForm (commutatorLie A))
    (x : A.carrier) : φ.toFun (A.neg x) = k.neg (φ.toFun x) :=
  lieForm_neg φ x

lemma commLie_map_smul {k : CommRing} {A : AssocAlg k} (φ : LieLinearForm (commutatorLie A))
    (r : k.carrier) (x : A.carrier) : φ.toFun (A.smul r x) = k.mul r (φ.toFun x) :=
  φ.map_smul r x

lemma part1 (k : CommRing) (A : AssocAlg k) (φ : LieLinearForm (commutatorLie A)) :
    IsCE1Cocycle (commutatorLie A) φ ↔
      ∀ a b : A.carrier, φ.toFun (A.mul a b) = φ.toFun (A.mul b a) := by
  constructor
  · intro h a b
    have h0 : φ.toFun (A.add (A.mul a b) (A.neg (A.mul b a))) = k.zero := h a b
    rw [commLie_map_add, commLie_map_neg] at h0
    exact (cr_add_neg_eq_zero k).mp h0
  · intro h a b
    let x : A.carrier := a
    let y : A.carrier := b
    show φ.toFun (A.add (A.mul x y) (A.neg (A.mul y x))) = k.zero
    rw [commLie_map_add, commLie_map_neg]
    exact (cr_add_neg_eq_zero k).mpr (h x y)

lemma part2 (k : CommRing) (g : LieAlg k) (lam : LieLinearForm g) :
    ∃ ω : CE2Cocycle g,
      (∀ x y, ω.toFun x y = lam.toFun (g.bracket x y)) ∧ IsCE2Coboundary g ω := by
  let ω : CE2Cocycle g := {
    toFun := fun x y => lam.toFun (g.bracket x y)
    map_add_left := fun x y z => by rw [g.bracket_add_left, lam.map_add]
    map_add_right := fun x y z => by rw [g.bracket_add_right, lam.map_add]
    map_smul_left := fun r x y => by rw [g.bracket_smul_left, lam.map_smul]
    map_smul_right := fun r x y => by rw [g.bracket_smul_right, lam.map_smul]
    alt := fun x => by rw [g.bracket_self, lieForm_zero]
    cocycle := fun x y z => by
      rw [lie_bracket_antisymm g (g.bracket x y) z,
        lie_bracket_antisymm g (g.bracket y z) x,
        lie_bracket_antisymm g (g.bracket z x) y,
        lieForm_neg, lieForm_neg, lieForm_neg,
        ← cr_neg_add, ← cr_neg_add, ← lam.map_add, ← lam.map_add,
        g.jacobi z x y, lieForm_zero, cr_neg_zero]
  }
  exact ⟨ω, fun _ _ => rfl, ⟨lam, fun _ _ => rfl⟩⟩

lemma part3 (k : CommRing) (g : LieAlg k) (ω : CE2Cocycle g) :
    ∃ (ext : LieAlg k) (h : ext.carrier = (g.carrier × k.carrier)),
      ∀ (x y : g.carrier) (c d : k.carrier),
        Eq.mp h (ext.bracket (Eq.mpr h (x, c)) (Eq.mpr h (y, d))) = (g.bracket x y, ω.toFun x y) := by
  let ext : LieAlg k := {
    carrier := g.carrier × k.carrier
    zero := (g.zero, k.zero)
    add := fun p q => (g.add p.1 q.1, k.add p.2 q.2)
    neg := fun p => (g.neg p.1, k.neg p.2)
    smul := fun r p => (g.smul r p.1, k.mul r p.2)
    bracket := fun p q => (g.bracket p.1 q.1, ω.toFun p.1 q.1)
    add_assoc := fun a b c => Prod.ext (g.add_assoc a.1 b.1 c.1) (k.add_assoc a.2 b.2 c.2)
    zero_add := fun a => Prod.ext (g.zero_add a.1) (k.zero_add a.2)
    add_comm := fun a b => Prod.ext (g.add_comm a.1 b.1) (k.add_comm a.2 b.2)
    add_left_neg := fun a => Prod.ext (g.add_left_neg a.1) (k.add_left_neg a.2)
    one_smul := fun a => Prod.ext (g.one_smul a.1) (k.one_mul a.2)
    mul_smul := fun r s a => Prod.ext (g.mul_smul r s a.1) (k.mul_assoc r s a.2)
    smul_add := fun r a b => Prod.ext (g.smul_add r a.1 b.1) (k.left_distrib r a.2 b.2)
    add_smul := fun r s a => Prod.ext (g.add_smul r s a.1) (cr_right_distrib k r s a.2)
    bracket_add_left := fun a b c =>
      Prod.ext (g.bracket_add_left a.1 b.1 c.1) (ω.map_add_left a.1 b.1 c.1)
    bracket_add_right := fun a b c =>
      Prod.ext (g.bracket_add_right a.1 b.1 c.1) (ω.map_add_right a.1 b.1 c.1)
    bracket_smul_left := fun r a b =>
      Prod.ext (g.bracket_smul_left r a.1 b.1) (ω.map_smul_left r a.1 b.1)
    bracket_smul_right := fun r a b =>
      Prod.ext (g.bracket_smul_right r a.1 b.1) (ω.map_smul_right r a.1 b.1)
    bracket_self := fun a => Prod.ext (g.bracket_self a.1) (ω.alt a.1)
    jacobi := fun a b c => by
      apply Prod.ext
      · exact g.jacobi a.1 b.1 c.1
      · change k.add (k.add (ω.toFun a.1 (g.bracket b.1 c.1)) (ω.toFun b.1 (g.bracket c.1 a.1)))
          (ω.toFun c.1 (g.bracket a.1 b.1)) = k.zero
        rw [ce2_antisymm ω a.1 (g.bracket b.1 c.1),
          ce2_antisymm ω b.1 (g.bracket c.1 a.1),
          ce2_antisymm ω c.1 (g.bracket a.1 b.1),
          ← cr_neg_add, ← cr_neg_add, ω.cocycle b.1 c.1 a.1, cr_neg_zero]
  }
  exact ⟨ext, rfl, fun _ _ _ _ => rfl⟩

lemma part4 (k : CharZeroBase) (A : AssocAlg k.toCommRing) (x d : A.carrier)
    (hdx : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) :
    (∀ m n : Nat,
      A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
            (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
      A.smul (natCast k.toCommRing (m + 1)) (A.mul (algPow A x m) (algPow A d n))) ∧
    (∀ (φ : LieLinearForm (commutatorLie A)),
      IsCE1Cocycle (commutatorLie A) φ →
      ∀ a : A.carrier, WeylSubalg A x d a → φ.toFun a = k.zero) := by
  have hcomm : ∀ m n : Nat,
      A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
            (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
      A.smul (natCast k.toCommRing (m + 1)) (A.mul (algPow A x m) (algPow A d n)) := by
    intro m n
    rw [aa_bracket_mul_right A d (algPow A x (m + 1)) (algPow A d n),
      weyl_bracket_pow_x A x d hdx m,
      aa_algPow_comm_self A d n, aa_add_right_neg, aa_mul_zero, aa_add_zero, A.smul_mul]
  refine ⟨hcomm, ?_⟩
  intro φ hφ a ha
  induction ha with
  | mono m n =>
    have h0 : φ.toFun (A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
      (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d))) = k.zero :=
      hφ d (A.mul (algPow A x (m + 1)) (algPow A d n))
    rw [hcomm m n, commLie_map_smul] at h0
    obtain ⟨u, hu⟩ := k.invNat (m + 1) (Nat.succ_ne_zero m)
    have h1 := congrArg (fun z => k.toCommRing.mul u z) h0
    rw [← k.mul_assoc, k.mul_comm u, hu, k.one_mul, cr_mul_zero] at h1
    exact h1
  | add _ _ ih1 ih2 =>
    rw [commLie_map_add, ih1, ih2, k.zero_add]
  | smul r _ ih =>
    rw [commLie_map_smul, ih, cr_mul_zero]

end MainParts

section BandOpHelpers

lemma intSum_eq_single (k : CommRing) (lo : Int) (n : Nat) (x : Int) (f : Int → k.carrier)
    (hx1 : lo ≤ x) (hx2 : x < lo + (n : Int))
    (hf : ∀ y : Int, lo ≤ y → y < lo + (n : Int) → y ≠ x → f y = k.zero) :
    intSum k lo n f = f x := by
  let d1 : Nat := (x - lo).toNat
  let d2 : Nat := (lo + (n : Int) - (x + 1)).toNat
  have hn : n = d1 + (1 + d2) := by omega
  have hlo : lo + (d1 : Int) = x := by omega
  rw [hn, intSum_split, intSum_split, hlo]
  have h1 : intSum k lo d1 f = k.zero := by
    apply intSum_all_zero
    intro i hi
    exact hf (lo + (i : Int)) (by omega) (by omega) (by omega)
  have h2 : intSum k (x + 1) d2 f = k.zero := by
    apply intSum_all_zero
    intro i hi
    exact hf (x + 1 + (i : Int)) (by omega) (by omega) (by omega)
  have hmid : intSum k x 1 f = f x := by
    change k.add k.zero (f (x + (0 : Int))) = f x
    have hx0 : x + (0 : Int) = x := by omega
    rw [hx0, k.zero_add]
  have hlo1 : x + ((1 : Nat) : Int) = x + 1 := by omega
  rw [h1, hmid, hlo1, h2, cr_add_zero, k.zero_add]

lemma bandMul_right_shift (k : CommRing) (A : BandOp k) (m : Int) (r c : Int) :
    (bandMul A (shiftOp k m)).val r c = A.val r (c + m) := by
  change intSum k (c - (m.natAbs : Int)) (2 * m.natAbs + 1)
    (fun s => k.mul (A.val r s) (if s = c + m then k.one else k.zero)) = A.val r (c + m)
  rw [intSum_eq_single k (c - (m.natAbs : Int)) (2 * m.natAbs + 1) (c + m) _ (by omega) (by omega)]
  · rw [if_pos rfl, cr_mul_one]
  · intro y _ _ hy
    rw [if_neg hy, cr_mul_zero]

lemma bandMul_left_shift (k : CommRing) (m : Int) (B : BandOp k) (r c : Int) :
    (bandMul (shiftOp k m) B).val r c = B.val (r - m) c := by
  change intSum k (c - (B.width : Int)) (2 * B.width + 1)
    (fun s => k.mul (if r = s + m then k.one else k.zero) (B.val s c)) = B.val (r - m) c
  by_cases hrange : c - (B.width : Int) ≤ r - m ∧ r - m < c - (B.width : Int) + ((2 * B.width + 1 : Nat) : Int)
  · rw [intSum_eq_single k (c - (B.width : Int)) (2 * B.width + 1) (r - m) _ hrange.1 hrange.2]
    · rw [if_pos (by omega), k.one_mul]
    · intro y _ _ hy
      rw [if_neg (by omega), cr_zero_mul]
  · have hvan : B.val (r - m) c = k.zero := B.vanish (r - m) c (by omega)
    rw [hvan]
    apply intSum_all_zero
    intro i hi
    rw [if_neg (by omega), cr_zero_mul]

lemma bandMul_right_euler (k : CommRing) (A : BandOp k) (r c : Int) :
    (bandMul A (eulerOp k)).val r c = k.mul (A.val r c) (intCast k c) := by
  change intSum k (c - ((eulerOp k).width : Int)) (2 * (eulerOp k).width + 1)
    (fun s => k.mul (A.val r s) (if s = c then intCast k c else k.zero)) = k.mul (A.val r c) (intCast k c)
  dsimp [eulerOp, intSum]
  have hc0 : c - (0 : Int) + (0 : Int) = c := by omega
  rw [hc0, if_pos rfl, k.zero_add]

lemma bandMul_shift_1_neg1 (k : CommRing) :
    BandOpEq (bandMul (shiftOp k 1) (shiftOp k (-1))) (shiftOp k 0) := by
  intro r c
  rw [bandMul_right_shift]
  dsimp [shiftOp]
  by_cases h : r = c
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

lemma bandMul_shift_neg1_1 (k : CommRing) :
    BandOpEq (bandMul (shiftOp k (-1)) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  rw [bandMul_right_shift]
  dsimp [shiftOp]
  by_cases h : r = c
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

lemma bandBracket_deriv_shift1 (k : CommRing) :
    BandOpEq (bandBracket (derivOp k) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  change k.add ((bandMul (derivOp k) (shiftOp k 1)).val r c)
    (k.neg ((bandMul (shiftOp k 1) (derivOp k)).val r c)) = (shiftOp k 0).val r c
  rw [bandMul_right_shift, bandMul_left_shift]
  dsimp [derivOp, shiftOp]
  by_cases h : r = c
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [cr_intCast_add_one, k.add_comm (intCast k c) k.one, k.add_assoc,
      cr_add_right_neg, cr_add_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      cr_neg_zero, k.zero_add]

lemma bandBracket_euler_shift1 (k : CommRing) :
    BandOpEq (bandBracket (eulerOp k) (shiftOp k 1)) (shiftOp k 1) := by
  intro r c
  change k.add ((bandMul (eulerOp k) (shiftOp k 1)).val r c)
    (k.neg ((bandMul (shiftOp k 1) (eulerOp k)).val r c)) = (shiftOp k 1).val r c
  rw [bandMul_right_shift, bandMul_right_euler]
  dsimp [shiftOp, eulerOp]
  by_cases h : r = c + 1
  · rw [if_pos (by omega), if_pos h, k.one_mul]
    rw [cr_intCast_add_one, k.add_comm (intCast k c) k.one, k.add_assoc,
      cr_add_right_neg, cr_add_zero]
  · rw [if_neg (by omega), if_neg h, cr_zero_mul, cr_neg_zero, k.zero_add]

lemma bandBracket_euler_shiftn1 (k : CommRing) :
    BandOpEq (bandBracket (eulerOp k) (shiftOp k (-1))) (bandNeg (shiftOp k (-1))) := by
  intro r c
  change k.add ((bandMul (eulerOp k) (shiftOp k (-1))).val r c)
    (k.neg ((bandMul (shiftOp k (-1)) (eulerOp k)).val r c)) = (bandNeg (shiftOp k (-1))).val r c
  rw [bandMul_right_shift, bandMul_right_euler]
  dsimp [bandNeg, shiftOp, eulerOp]
  by_cases h : r = c - 1
  · rw [if_pos (by omega), if_pos (by omega), k.one_mul]
    have hc1 : c + (-1 : Int) = c - 1 := by omega
    rw [hc1, cr_intCast_sub_one, k.add_comm (intCast k c) (k.neg k.one), k.add_assoc,
      cr_add_right_neg, cr_add_zero]
  · rw [if_neg (by omega), if_neg (by omega), cr_zero_mul, cr_neg_zero, k.zero_add]

lemma kp_self (k : CommRing) (A : BandOp k) :
    kacPetersonCocycle A A = k.zero := by
  unfold kacPetersonCocycle
  apply intSum_all_zero
  intro r _
  apply intSum_all_zero
  intro s _
  exact cr_add_right_neg k _

lemma kp_skew (k : CommRing) (A B : BandOp k) :
    kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A) := by
  unfold kacPetersonCocycle
  have hW : A.width + B.width = B.width + A.width := Nat.add_comm _ _
  rw [← intSum_neg]
  rw [hW]
  apply intSum_congr
  intro r _
  rw [← intSum_neg]
  apply intSum_congr
  intro s _
  rw [cr_neg_add, cr_neg_neg, k.add_comm]

lemma kp_shift1_shiftn1 (k : CommRing) :
    kacPetersonCocycle (shiftOp k 1) (shiftOp k (-1)) = k.one := by
  have hW : (shiftOp k 1).width + (shiftOp k (-1)).width = 2 := rfl
  unfold kacPetersonCocycle
  rw [hW]
  have hterm : ∀ r s : Nat, r < 2 → s < 2 →
      k.add (k.mul ((shiftOp k 1).val (0 + (r : Int)) (-((2 : Nat) : Int) + (s : Int)))
                   ((shiftOp k (-1)).val (-((2 : Nat) : Int) + (s : Int)) (0 + (r : Int))))
            (k.neg (k.mul ((shiftOp k (-1)).val (0 + (r : Int)) (-((2 : Nat) : Int) + (s : Int)))
                          ((shiftOp k 1).val (-((2 : Nat) : Int) + (s : Int)) (0 + (r : Int))))) =
      if r = 0 ∧ s = 1 then k.one else k.zero := by
    intro r s hr hs
    dsimp [shiftOp]
    by_cases h01 : r = 0 ∧ s = 1
    · rcases h01 with ⟨rfl, rfl⟩
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        if_pos ⟨rfl, rfl⟩, cr_mul_one, cr_zero_mul, cr_neg_zero, cr_add_zero]
    · rw [if_neg h01, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        cr_zero_mul, cr_neg_zero, k.zero_add]
  dsimp only [intSum]
  rw [hterm 0 0 (by omega) (by omega), hterm 0 1 (by omega) (by omega),
      hterm 1 0 (by omega) (by omega), hterm 1 1 (by omega) (by omega)]
  rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, if_neg (by omega), if_neg (by omega),
    k.zero_add, k.zero_add, k.zero_add, cr_add_zero, cr_add_zero]

section CocycleJacobi

variable (k : CommRing)

lemma bandMul_val_eq_sum_of_bound (X Y : BandOp k) (W0 M K : Nat)
    (hY : Y.width ≤ W0) (hMK : M + W0 ≤ K)
    {i j : Int} (hj : -(M : Int) ≤ j ∧ j < (M : Int)) :
    (bandMul X Y).val i j =
      intSum k (-(K : Int)) (2 * K) (fun u => k.mul (X.val i u) (Y.val u j)) := by
  change intSum k (j - (Y.width : Int)) (2 * Y.width + 1) (fun u => k.mul (X.val i u) (Y.val u j)) =
    intSum k (-(K : Int)) (2 * K) (fun u => k.mul (X.val i u) (Y.val u j))
  apply intSum_extend_left k (j - (Y.width : Int)) (-(K : Int)) (2 * Y.width + 1) (2 * K)
  · omega
  · omega
  · intro u _ _ hu
    have hYv : Y.val u j = k.zero := Y.vanish u j (by omega)
    rw [hYv, cr_mul_zero]

lemma kp_eq_sum_of_bound (X Y : BandOp k) (M : Nat)
    (hW : X.width + Y.width ≤ M) :
    kacPetersonCocycle X Y =
      intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
        k.add (k.mul (X.val r s) (Y.val s r)) (k.neg (k.mul (Y.val r s) (X.val s r))))) := by
  unfold kacPetersonCocycle
  let W := X.width + Y.width
  trans intSum k 0 M (fun r => intSum k (-(W : Int)) W (fun s =>
    k.add (k.mul (X.val r s) (Y.val s r)) (k.neg (k.mul (Y.val r s) (X.val s r)))))
  · apply intSum_extend_left k 0 0 W M (by omega) (by omega)
    intro r hr0 _ hr
    apply intSum_all_zero
    intro s hs
    have hrW : W ≤ r := by omega
    have hs0 : (-(W : Int) + (s : Int)) < 0 := by omega
    have hXr : X.val r (-(W : Int) + (s : Int)) = k.zero :=
      X.vanish r _ (Or.inl (by omega))
    have hYr : Y.val r (-(W : Int) + (s : Int)) = k.zero :=
      Y.vanish r _ (Or.inl (by omega))
    rw [hXr, hYr, cr_zero_mul, cr_zero_mul, cr_neg_zero, k.zero_add]
  · apply intSum_congr
    intro r _
    apply intSum_extend_left k (-(W : Int)) (-(M : Int)) W M (by omega) (by omega)
    intro s _ _ hs
    have hsW : s < -(W : Int) := by omega
    have hXr : X.val (0 + (r : Int)) s = k.zero := X.vanish _ s (Or.inl (by omega))
    have hYr : Y.val (0 + (r : Int)) s = k.zero := Y.vanish _ s (Or.inl (by omega))
    rw [hXr, hYr, cr_zero_mul, cr_zero_mul, cr_neg_zero, k.zero_add]

def triTerm (X Y Z : BandOp k) (i j l : Int) : k.carrier :=
  k.mul (k.mul (X.val i j) (Y.val j l)) (Z.val l i)

lemma triTerm_cyc (X Y Z : BandOp k) (i j l : Int) :
    triTerm k X Y Z i j l = triTerm k Y Z X j l i := by
  unfold triTerm
  rw [k.mul_assoc, k.mul_comm (X.val i j)]

def Tppn (K : Nat) (X Y Z : BandOp k) : k.carrier :=
  intSum k 0 K (fun i => intSum k 0 K (fun j => intSum k (-(K : Int)) K (fun l =>
    triTerm k X Y Z i j l)))

def Tpnn (K : Nat) (X Y Z : BandOp k) : k.carrier :=
  intSum k 0 K (fun i => intSum k (-(K : Int)) K (fun j => intSum k (-(K : Int)) K (fun l =>
    triTerm k X Y Z i j l)))

def Tnpp (K : Nat) (X Y Z : BandOp k) : k.carrier :=
  intSum k (-(K : Int)) K (fun i => intSum k 0 K (fun j => intSum k 0 K (fun l =>
    triTerm k X Y Z i j l)))

def Tnnp (K : Nat) (X Y Z : BandOp k) : k.carrier :=
  intSum k (-(K : Int)) K (fun i => intSum k (-(K : Int)) K (fun j => intSum k 0 K (fun l =>
    triTerm k X Y Z i j l)))

lemma Tnpp_eq_Tppn (K : Nat) (X Y Z : BandOp k) :
    Tnpp k K X Y Z = Tppn k K Y Z X := by
  unfold Tnpp Tppn
  rw [intSum_comm]
  apply intSum_congr
  intro j _
  rw [intSum_comm]
  apply intSum_congr
  intro l _
  apply intSum_congr
  intro i _
  exact triTerm_cyc k X Y Z (-(K : Int) + (i : Int)) (0 + (j : Int)) (0 + (l : Int))

lemma Tnnp_eq_Tpnn (K : Nat) (X Y Z : BandOp k) :
    Tnnp k K X Y Z = Tpnn k K Z X Y := by
  unfold Tnnp Tpnn
  rw [show (intSum k (-(K : Int)) K fun i => intSum k (-(K : Int)) K fun j =>
      intSum k 0 K fun l => triTerm k X Y Z i j l) =
    intSum k (-(K : Int)) K fun i => intSum k 0 K fun l =>
      intSum k (-(K : Int)) K fun j => triTerm k X Y Z i j l by
    apply intSum_congr
    intro i _
    rw [intSum_comm]]
  rw [intSum_comm]
  apply intSum_congr
  intro l _
  apply intSum_congr
  intro i _
  apply intSum_congr
  intro j _
  rw [triTerm_cyc k X Y Z, triTerm_cyc k Y Z X]

lemma kp_bracket_expand (A B C X Y Z : BandOp k)
    (hXYZ : X.width + Y.width + Z.width ≤ A.width + B.width + C.width) :
    let W0 := A.width + B.width + C.width
    let M := 2 * W0 + 1
    let K := 3 * W0 + 2
    kacPetersonCocycle (bandBracket X Y) Z =
      k.add (k.add (k.add (Tppn k K X Y Z) (Tpnn k K X Y Z))
                   (k.neg (k.add (Tppn k K Y Z X) (Tpnn k K Z X Y))))
            (k.neg (k.add (k.add (Tppn k K Y X Z) (Tpnn k K Y X Z))
                          (k.neg (k.add (Tppn k K X Z Y) (Tpnn k K Z Y X))))) := by
  intro W0 M K
  have hW : (bandBracket X Y).width + Z.width ≤ M := by
    change ((X.width + Y.width) + (Y.width + X.width)) + Z.width ≤ M
    omega
  have hZ : Z.width ≤ W0 := by omega
  rw [kp_eq_sum_of_bound k (bandBracket X Y) Z M hW]
  have hXY_rs : ∀ r : Nat, r < M → ∀ s : Nat, s < M →
      (bandBracket X Y).val (0 + (r : Int)) (-(M : Int) + (s : Int)) =
        k.add (intSum k (-(K : Int)) (2 * K) (fun u => k.mul (X.val (0 + (r : Int)) u) (Y.val u (-(M : Int) + (s : Int)))))
              (k.neg (intSum k (-(K : Int)) (2 * K) (fun u => k.mul (Y.val (0 + (r : Int)) u) (X.val u (-(M : Int) + (s : Int)))))) := by
    intro r hr s hs
    change k.add ((bandMul X Y).val (0 + (r : Int)) (-(M : Int) + (s : Int)))
      (k.neg ((bandMul Y X).val (0 + (r : Int)) (-(M : Int) + (s : Int)))) = _
    rw [bandMul_val_eq_sum_of_bound k X Y W0 M K (by omega) (by omega) ⟨by omega, by omega⟩,
        bandMul_val_eq_sum_of_bound k Y X W0 M K (by omega) (by omega) ⟨by omega, by omega⟩]
  have hXY_sr : ∀ r : Nat, r < M → ∀ s : Nat, s < M →
      (bandBracket X Y).val (-(M : Int) + (s : Int)) (0 + (r : Int)) =
        k.add (intSum k (-(K : Int)) (2 * K) (fun u => k.mul (X.val (-(M : Int) + (s : Int)) u) (Y.val u (0 + (r : Int)))))
              (k.neg (intSum k (-(K : Int)) (2 * K) (fun u => k.mul (Y.val (-(M : Int) + (s : Int)) u) (X.val u (0 + (r : Int)))))) := by
    intro r hr s hs
    change k.add ((bandMul X Y).val (-(M : Int) + (s : Int)) (0 + (r : Int)))
      (k.neg ((bandMul Y X).val (-(M : Int) + (s : Int)) (0 + (r : Int)))) = _
    rw [bandMul_val_eq_sum_of_bound k X Y W0 M K (by omega) (by omega) ⟨by omega, by omega⟩,
        bandMul_val_eq_sum_of_bound k Y X W0 M K (by omega) (by omega) ⟨by omega, by omega⟩]
  have hcongr :
      intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
        k.add (k.mul ((bandBracket X Y).val r s) (Z.val s r))
              (k.neg (k.mul (Z.val r s) ((bandBracket X Y).val s r))))) =
      k.add
        (k.add (intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
                  intSum k (-(K : Int)) (2 * K) (fun u => triTerm k X Y Z r u s))))
               (k.neg (intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
                  intSum k (-(K : Int)) (2 * K) (fun u => triTerm k X Y Z s u r))))))
        (k.neg
          (k.add (intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
                    intSum k (-(K : Int)) (2 * K) (fun u => triTerm k Y X Z r u s))))
                 (k.neg (intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
                    intSum k (-(K : Int)) (2 * K) (fun u => triTerm k Y X Z s u r))))))) := by
    have hstep1 :
        intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
          k.add (k.mul ((bandBracket X Y).val r s) (Z.val s r))
                (k.neg (k.mul (Z.val r s) ((bandBracket X Y).val s r))))) =
        intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
          k.add
            (k.add (intSum k (-(K : Int)) (2 * K) (fun u => triTerm k X Y Z r u s))
                   (k.neg (intSum k (-(K : Int)) (2 * K) (fun u => triTerm k X Y Z s u r))))
            (k.neg
              (k.add (intSum k (-(K : Int)) (2 * K) (fun u => triTerm k Y X Z r u s))
                     (k.neg (intSum k (-(K : Int)) (2 * K) (fun u => triTerm k Y X Z s u r))))))) := by
      apply intSum_congr
      intro r hr
      apply intSum_congr
      intro s hs
      rw [hXY_rs r hr s hs, hXY_sr r hr s hs]
      rw [cr_right_distrib, cr_mul_neg_left, ← intSum_mul_right, ← intSum_mul_right]
      rw [k.left_distrib, cr_mul_neg_right, ← intSum_mul_left, ← intSum_mul_left]
      have hcomm1 : ∀ P Q : BandOp k,
          intSum k (-(K : Int)) (2 * K) (fun u => k.mul (Z.val (0 + (r : Int)) (-(M : Int) + (s : Int)))
            (k.mul (P.val (-(M : Int) + (s : Int)) u) (Q.val u (0 + (r : Int))))) =
          intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q Z (-(M : Int) + (s : Int)) u (0 + (r : Int))) := by
        intro P Q
        apply intSum_congr
        intro u _
        unfold triTerm
        exact k.mul_comm _ _
      rw [hcomm1 X Y, hcomm1 Y X]
      have htr1 : ∀ P Q : BandOp k,
          intSum k (-(K : Int)) (2 * K) (fun u => k.mul (k.mul (P.val (0 + (r : Int)) u) (Q.val u (-(M : Int) + (s : Int))))
            (Z.val (-(M : Int) + (s : Int)) (0 + (r : Int)))) =
          intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q Z (0 + (r : Int)) u (-(M : Int) + (s : Int))) := fun _ _ => rfl
      rw [htr1 X Y, htr1 Y X]
      rw [cr_neg_add, cr_neg_add, cr_neg_neg, cr_add_add_swap]
    rw [hstep1]
    simp only [intSum_add, intSum_neg]
  rw [hcongr]
  have hP : ∀ P Q R : BandOp k, R.width ≤ W0 →
      intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
        intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R r u s))) =
      k.add (Tppn k K P Q R) (Tpnn k K P Q R) := by
    intro P Q R hR
    have hext1 :
        intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
          intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R r u s))) =
        intSum k 0 K (fun r => intSum k (-(K : Int)) K (fun s =>
          intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R r u s))) := by
      trans intSum k 0 K (fun r => intSum k (-(M : Int)) M (fun s =>
        intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R r u s)))
      · apply intSum_extend_left k 0 0 M K (by omega) (by omega)
        intro r _ _ hr
        apply intSum_all_zero
        intro s hs
        apply intSum_all_zero
        intro u _
        unfold triTerm
        have hRv : R.val (-(M : Int) + (s : Int)) r = k.zero := R.vanish _ r (by omega)
        rw [hRv, cr_mul_zero]
      · apply intSum_congr
        intro r hr
        apply intSum_extend_left k (-(M : Int)) (-(K : Int)) M K (by omega) (by omega)
        intro s _ _ hs
        apply intSum_all_zero
        intro u _
        unfold triTerm
        have hRv : R.val s (0 + (r : Int)) = k.zero := R.vanish s _ (by omega)
        rw [hRv, cr_mul_zero]
    rw [hext1]
    have h2K : 2 * K = K + K := by omega
    have hsplit : ∀ r s : Int,
        intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R r u s) =
        k.add (intSum k (-(K : Int)) K (fun u => triTerm k P Q R r u s))
              (intSum k 0 K (fun u => triTerm k P Q R r u s)) := by
      intro r s
      rw [h2K, intSum_split]
      have h0 : -(K : Int) + (K : Int) = 0 := by omega
      rw [h0]
    simp only [hsplit, intSum_add]
    rw [k.add_comm]
    apply congrArg₂ k.add
    · unfold Tppn
      apply intSum_congr
      intro r _
      rw [intSum_comm]
    · unfold Tpnn
      apply intSum_congr
      intro r _
      rw [intSum_comm]
  have hQ : ∀ P Q R : BandOp k, R.width ≤ W0 →
      intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
        intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R s u r))) =
      k.add (Tppn k K Q R P) (Tpnn k K R P Q) := by
    intro P Q R hR
    have hext1 :
        intSum k 0 M (fun r => intSum k (-(M : Int)) M (fun s =>
          intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R s u r))) =
        intSum k 0 K (fun r => intSum k (-(K : Int)) K (fun s =>
          intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R s u r))) := by
      trans intSum k 0 K (fun r => intSum k (-(M : Int)) M (fun s =>
        intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R s u r)))
      · apply intSum_extend_left k 0 0 M K (by omega) (by omega)
        intro r _ _ hr
        apply intSum_all_zero
        intro s hs
        apply intSum_all_zero
        intro u _
        unfold triTerm
        have hRv : R.val r (-(M : Int) + (s : Int)) = k.zero := R.vanish r _ (by omega)
        rw [hRv, cr_mul_zero]
      · apply intSum_congr
        intro r hr
        apply intSum_extend_left k (-(M : Int)) (-(K : Int)) M K (by omega) (by omega)
        intro s _ _ hs
        apply intSum_all_zero
        intro u _
        unfold triTerm
        have hRv : R.val (0 + (r : Int)) s = k.zero := R.vanish _ s (by omega)
        rw [hRv, cr_mul_zero]
    rw [hext1]
    have h2K : 2 * K = K + K := by omega
    have hsplit : ∀ r s : Int,
        intSum k (-(K : Int)) (2 * K) (fun u => triTerm k P Q R s u r) =
        k.add (intSum k (-(K : Int)) K (fun u => triTerm k P Q R s u r))
              (intSum k 0 K (fun u => triTerm k P Q R s u r)) := by
      intro r s
      rw [h2K, intSum_split]
      have h0 : -(K : Int) + (K : Int) = 0 := by omega
      rw [h0]
    simp only [hsplit, intSum_add]
    rw [k.add_comm]
    apply congrArg₂ k.add
    · rw [← Tnpp_eq_Tppn k K P Q R]
      unfold Tnpp
      rw [intSum_comm]
      apply intSum_congr
      intro j _
      rw [intSum_comm]
    · rw [← Tnnp_eq_Tpnn k K P Q R]
      unfold Tnnp
      rw [intSum_comm]
      apply intSum_congr
      intro j _
      rw [intSum_comm]
  rw [hP X Y Z hZ, hQ X Y Z hZ, hP Y X Z hZ, hQ Y X Z hZ]

lemma kp_jacobi (A B C : BandOp k) :
    k.add (k.add (kacPetersonCocycle (bandBracket A B) C)
                 (kacPetersonCocycle (bandBracket B C) A))
          (kacPetersonCocycle (bandBracket C A) B) = k.zero := by
  have h1 := kp_bracket_expand k A B C A B C (by omega)
  have h2 := kp_bracket_expand k A B C B C A (by omega)
  have h3 := kp_bracket_expand k A B C C A B (by omega)
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]
  have hcyc : ∀ (f1 f2 f3 g1 g2 g3 : k.carrier),
      k.add (k.add
        (k.add (k.add f1 g1) (k.neg (k.add f2 g3)))
        (k.add (k.add f2 g2) (k.neg (k.add f3 g1))))
        (k.add (k.add f3 g3) (k.neg (k.add f1 g2))) = k.zero := by
    intro f1 f2 f3 g1 g2 g3
    rw [cr_neg_add, cr_neg_add, cr_neg_add,
      cr_add_add_swap k (k.add f1 g1) (k.add (k.neg f2) (k.neg g3))
        (k.add f2 g2) (k.add (k.neg f3) (k.neg g1)),
      cr_add_add_swap k f1 g1 f2 g2,
      cr_add_add_swap k (k.neg f2) (k.neg g3) (k.neg f3) (k.neg g1),
      cr_add_add_swap k (k.add f1 f2) (k.add g1 g2)
        (k.add (k.neg f2) (k.neg f3)) (k.add (k.neg g3) (k.neg g1)),
      k.add_comm f1 f2,
      cr_add_add_swap k f2 f1 (k.neg f2) (k.neg f3),
      cr_add_right_neg, k.zero_add,
      k.add_comm (k.neg g3) (k.neg g1),
      cr_add_add_swap k g1 g2 (k.neg g1) (k.neg g3),
      cr_add_right_neg, k.zero_add,
      ← k.add_assoc (k.add (k.add f1 (k.neg f3)) (k.add g2 (k.neg g3))) (k.add f3 g3),
      cr_add_add_swap k (k.add f1 (k.neg f3)) (k.add g2 (k.neg g3)) f3 g3,
      k.add_assoc f1 (k.neg f3) f3, k.add_left_neg, cr_add_zero,
      k.add_assoc g2 (k.neg g3) g3, k.add_left_neg, cr_add_zero,
      cr_add_neg_cancel_pair]
  have hanti : ∀ (u1 u2 v1 v2 : k.carrier),
      k.add (k.add u1 (k.neg v1)) (k.add u2 (k.neg v2)) =
      k.add (k.add u1 u2) (k.neg (k.add v1 v2)) := by
    intro u1 u2 v1 v2
    rw [cr_add_add_swap, cr_neg_add]
  have hsplit3 : ∀ (a1 b1 a2 b2 a3 b3 : k.carrier),
      k.add (k.add (k.add a1 (k.neg b1)) (k.add a2 (k.neg b2))) (k.add a3 (k.neg b3)) =
      k.add (k.add (k.add a1 a2) a3) (k.neg (k.add (k.add b1 b2) b3)) := by
    intro a1 b1 a2 b2 a3 b3
    rw [hanti a1 a2 b1 b2, hanti (k.add a1 a2) a3 (k.add b1 b2) b3]
  rw [hsplit3]
  rw [hcyc (Tppn k (3 * (A.width + B.width + C.width) + 2) A B C)
           (Tppn k (3 * (A.width + B.width + C.width) + 2) B C A)
           (Tppn k (3 * (A.width + B.width + C.width) + 2) C A B)
           (Tpnn k (3 * (A.width + B.width + C.width) + 2) A B C)
           (Tpnn k (3 * (A.width + B.width + C.width) + 2) B C A)
           (Tpnn k (3 * (A.width + B.width + C.width) + 2) C A B)]
  have hcyc_alt : ∀ (f1 f2 f3 g1 g2 g3 : k.carrier),
      k.add (k.add
        (k.add (k.add f1 g1) (k.neg (k.add f2 g3)))
        (k.add (k.add f3 g3) (k.neg (k.add f1 g2))))
        (k.add (k.add f2 g2) (k.neg (k.add f3 g1))) = k.zero := by
    intro f1 f2 f3 g1 g2 g3
    rw [k.add_assoc, k.add_comm (k.add (k.add f3 g3) _), ← k.add_assoc]
    exact hcyc f1 f2 f3 g1 g2 g3
  rw [hcyc_alt (Tppn k (3 * (A.width + B.width + C.width) + 2) B A C)
               (Tppn k (3 * (A.width + B.width + C.width) + 2) A C B)
               (Tppn k (3 * (A.width + B.width + C.width) + 2) C B A)
               (Tpnn k (3 * (A.width + B.width + C.width) + 2) B A C)
               (Tpnn k (3 * (A.width + B.width + C.width) + 2) A C B)
               (Tpnn k (3 * (A.width + B.width + C.width) + 2) C B A)]
  rw [cr_neg_zero, cr_add_zero]

end CocycleJacobi

lemma part5 (k : CharZeroBase) :
    BandOpEq (bandMul (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1))) (shiftOp k.toCommRing 0) ∧
    BandOpEq (bandMul (shiftOp k.toCommRing (-1)) (shiftOp k.toCommRing 1)) (shiftOp k.toCommRing 0) ∧
    BandOpEq (bandBracket (derivOp k.toCommRing) (shiftOp k.toCommRing 1)) (shiftOp k.toCommRing 0) ∧
    BandOpEq (bandBracket (eulerOp k.toCommRing) (shiftOp k.toCommRing 1)) (shiftOp k.toCommRing 1) ∧
    BandOpEq (bandBracket (eulerOp k.toCommRing) (shiftOp k.toCommRing (-1)))
      (bandNeg (shiftOp k.toCommRing (-1))) ∧
    (∀ A B : BandOp k.toCommRing, kacPetersonCocycle A A = k.zero ∧
      kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A)) ∧
    (∀ A B C : BandOp k.toCommRing,
      k.add (k.add (kacPetersonCocycle (bandBracket A B) C)
                   (kacPetersonCocycle (bandBracket B C) A))
            (kacPetersonCocycle (bandBracket C A) B) = k.zero) ∧
    (BandOpEq (bandBracket (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)))
      (bandSmul k.zero (shiftOp k.toCommRing 0)) ∧
     kacPetersonCocycle (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)) = k.one ∧
     ∀ (lam : BandOp k.toCommRing → k.carrier),
       (∀ X Y, BandOpEq X Y → lam X = lam Y) →
       (∀ X Y, lam (bandAdd X Y) = k.add (lam X) (lam Y)) →
       ¬ (∀ X Y, kacPetersonCocycle X Y = lam (bandBracket X Y))) := by
  let R := k.toCommRing
  refine ⟨bandMul_shift_1_neg1 R, bandMul_shift_neg1_1 R,
    bandBracket_deriv_shift1 R, bandBracket_euler_shift1 R,
    bandBracket_euler_shiftn1 R,
    fun A B => ⟨kp_self R A, kp_skew R A B⟩,
    kp_jacobi R, ?_⟩
  have hbr : BandOpEq (bandBracket (shiftOp R 1) (shiftOp R (-1))) (bandSmul k.zero (shiftOp R 0)) := by
    intro r c
    change R.add ((bandMul (shiftOp R 1) (shiftOp R (-1))).val r c)
      (R.neg ((bandMul (shiftOp R (-1)) (shiftOp R 1)).val r c)) =
      R.mul k.zero ((shiftOp R 0).val r c)
    rw [bandMul_shift_1_neg1 R r c, bandMul_shift_neg1_1 R r c,
      cr_add_right_neg, cr_zero_mul]
  refine ⟨hbr, kp_shift1_shiftn1 R, ?_⟩
  intro lam hEq hAdd hCob
  let Z := bandSmul k.zero (shiftOp R 0)
  have hZZ : BandOpEq (bandAdd Z Z) Z := by
    intro r c
    change R.add (R.mul k.zero ((shiftOp R 0).val r c)) (R.mul k.zero ((shiftOp R 0).val r c)) =
      R.mul k.zero ((shiftOp R 0).val r c)
    rw [cr_zero_mul, k.zero_add]
  have hlamZZ : lam Z = R.add (lam Z) (lam Z) := by
    rw [← hAdd Z Z, hEq (bandAdd Z Z) Z hZZ]
  have hlam0 : lam Z = k.zero := cr_add_cancel_self R hlamZZ.symm
  have h1 : k.one = k.zero := by
    rw [← kp_shift1_shiftn1 R, hCob (shiftOp R 1) (shiftOp R (-1)),
      hEq (bandBracket (shiftOp R 1) (shiftOp R (-1))) Z hbr, hlam0]
  exact k.one_ne_zero h1

end BandOpHelpers

end OMA.P_mo_233860

theorem OMA.solution : type_of% @OMA.S_mo_233860.main := by
  exact ⟨OMA.P_mo_233860.part1, OMA.P_mo_233860.part2, OMA.P_mo_233860.part3,
    OMA.P_mo_233860.part4, OMA.P_mo_233860.part5⟩
