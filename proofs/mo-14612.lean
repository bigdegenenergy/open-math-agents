import OMAStatements.S_mo_14612
import Mathlib.Tactic.Ring

open OMA.S_mo_14612

namespace OMA.P_mo_14612

/-! ## Helper lemmas for AssocAlg -/

section AlgHelpers

lemma alg_add_neg_cancel {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

lemma alg_add_right_cancel {k : Type} [Field k] (A : AssocAlg k) {a b c : A.carrier}
    (h : A.add a c = A.add b c) : a = b := by
  have h1 := congrArg (fun t => A.add t (A.neg c)) h
  rw [A.add_assoc, A.add_assoc, alg_add_neg_cancel, A.add_zero, A.add_zero] at h1
  exact h1

lemma alg_eq_neg_of_add_eq_zero {k : Type} [Field k] (A : AssocAlg k) {a b : A.carrier}
    (h : A.add a b = A.zero) : a = A.neg b := by
  apply alg_add_right_cancel A (c := b)
  rw [h, A.neg_add_cancel]

lemma alg_neg_zero {k : Type} [Field k] (A : AssocAlg k) : A.neg A.zero = A.zero := by
  symm
  apply alg_eq_neg_of_add_eq_zero A
  rw [A.zero_add]

lemma alg_neg_neg {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.neg (A.neg a) = a := by
  symm
  apply alg_eq_neg_of_add_eq_zero A
  rw [alg_add_neg_cancel]

lemma alg_neg_add {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply alg_eq_neg_of_add_eq_zero A
  calc A.add (A.add (A.neg a) (A.neg b)) (A.add a b)
      = A.add (A.add (A.neg a) a) (A.add (A.neg b) b) := by
        rw [A.add_assoc, A.add_assoc]
        congr 1
        rw [← A.add_assoc, A.add_comm (A.neg b) a, A.add_assoc]
    _ = A.zero := by rw [A.neg_add_cancel, A.neg_add_cancel, A.zero_add]

lemma alg_sub_self {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.add a (A.neg a) = A.zero :=
  alg_add_neg_cancel A a

lemma alg_neg_sub {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.neg (A.add a (A.neg b)) = A.add b (A.neg a) := by
  rw [alg_neg_add, alg_neg_neg, A.add_comm]

lemma alg_sub_add_sub {k : Type} [Field k] (A : AssocAlg k) (a b c : A.carrier) :
    A.add (A.add a (A.neg b)) (A.add b (A.neg c)) = A.add a (A.neg c) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg b) b (A.neg c), A.neg_add_cancel, A.zero_add]

lemma alg_sub_add_sub_pair {k : Type} [Field k] (A : AssocAlg k) (a b c d : A.carrier) :
    A.add (A.add a c) (A.neg (A.add b d)) =
      A.add (A.add a (A.neg b)) (A.add c (A.neg d)) := by
  rw [alg_neg_add, A.add_assoc, A.add_assoc]
  congr 1
  rw [← A.add_assoc c (A.neg b) (A.neg d), A.add_comm c (A.neg b), A.add_assoc]

lemma alg_zero_mul {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.mul A.zero a = A.zero := by
  apply alg_add_right_cancel A (c := A.mul A.zero a)
  rw [← A.right_distrib, A.zero_add, A.zero_add]

lemma alg_mul_zero {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.mul a A.zero = A.zero := by
  apply alg_add_right_cancel A (c := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, A.zero_add]

lemma alg_neg_mul {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply alg_eq_neg_of_add_eq_zero A
  rw [← A.right_distrib, A.neg_add_cancel, alg_zero_mul]

lemma alg_mul_neg {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply alg_eq_neg_of_add_eq_zero A
  rw [← A.left_distrib, A.neg_add_cancel, alg_mul_zero]

lemma alg_smul_zero {k : Type} [Field k] (A : AssocAlg k) (c : k) :
    A.smul c A.zero = A.zero := by
  apply alg_add_right_cancel A (c := A.smul c A.zero)
  rw [← A.smul_add, A.zero_add, A.zero_add]

lemma alg_zero_smul {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.smul 0 a = A.zero := by
  apply alg_add_right_cancel A (c := A.smul 0 a)
  rw [← A.add_smul, zero_add, A.zero_add]

lemma alg_smul_neg {k : Type} [Field k] (A : AssocAlg k) (c : k) (a : A.carrier) :
    A.smul c (A.neg a) = A.neg (A.smul c a) := by
  apply alg_eq_neg_of_add_eq_zero A
  rw [← A.smul_add, A.neg_add_cancel, alg_smul_zero]

lemma alg_smul_sub {k : Type} [Field k] (A : AssocAlg k) (c : k) (a b : A.carrier) :
    A.add (A.smul c a) (A.neg (A.smul c b)) = A.smul c (A.add a (A.neg b)) := by
  rw [A.smul_add, alg_smul_neg]

lemma alg_mul_sub_mul {k : Type} [Field k] (A : AssocAlg k) (a1 a2 b1 b2 : A.carrier) :
    A.add (A.mul a1 a2) (A.neg (A.mul b1 b2)) =
      A.add (A.mul (A.add a1 (A.neg b1)) a2) (A.mul b1 (A.add a2 (A.neg b2))) := by
  rw [A.right_distrib, alg_neg_mul, A.left_distrib, alg_mul_neg]
  rw [A.add_assoc]
  congr 1
  rw [← A.add_assoc (A.neg (A.mul b1 a2)) (A.mul b1 a2), A.neg_add_cancel, A.zero_add]

lemma alg_comm_zero_right {k : Type} [Field k] (A : AssocAlg k) (x : A.carrier) :
    algComm A x A.zero = A.zero := by
  simp [algComm, alg_mul_zero, alg_zero_mul, alg_neg_zero, A.zero_add]

lemma alg_comm_one_right {k : Type} [Field k] (A : AssocAlg k) (x : A.carrier) :
    algComm A x A.one = A.zero := by
  simp [algComm, A.mul_one, A.one_mul, alg_add_neg_cancel]

lemma alg_comm_add_right {k : Type} [Field k] (A : AssocAlg k) (x a b : A.carrier) :
    algComm A x (A.add a b) = A.add (algComm A x a) (algComm A x b) := by
  simp only [algComm, A.left_distrib, A.right_distrib]
  exact alg_sub_add_sub_pair A (A.mul x a) (A.mul a x) (A.mul x b) (A.mul b x)

lemma alg_comm_neg_right {k : Type} [Field k] (A : AssocAlg k) (x a : A.carrier) :
    algComm A x (A.neg a) = A.neg (algComm A x a) := by
  simp only [algComm, alg_mul_neg, alg_neg_mul, alg_neg_add]

lemma alg_comm_smul_right {k : Type} [Field k] (A : AssocAlg k) (x : A.carrier) (c : k)
    (a : A.carrier) :
    algComm A x (A.smul c a) = A.smul c (algComm A x a) := by
  simp only [algComm, A.smul_mul_right, A.smul_mul_left, alg_smul_sub]

lemma alg_comm_mul_right {k : Type} [Field k] (A : AssocAlg k) (x a b : A.carrier) :
    algComm A x (A.mul a b) = A.add (A.mul (algComm A x a) b) (A.mul a (algComm A x b)) := by
  simp only [algComm, A.right_distrib, A.left_distrib, alg_neg_mul, alg_mul_neg, A.mul_assoc]
  rw [A.add_assoc]
  congr 1
  rw [← A.add_assoc (A.neg (A.mul a (A.mul x b))) (A.mul a (A.mul x b)),
    A.neg_add_cancel, A.zero_add]

lemma alg_shifted_mul_right {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (x b : A.carrier) :
    A.mul (shiftedElem χ x) b = A.add (A.mul b (shiftedElem χ x)) (algComm A x b) := by
  simp only [shiftedElem, algComm, A.right_distrib, A.left_distrib, alg_neg_mul, alg_mul_neg,
    A.smul_mul_left, A.smul_mul_right, A.one_mul, A.mul_one]
  calc A.add (A.mul x b) (A.neg (A.smul (χ.val x) b))
      = A.add (A.add (A.mul b x) (A.neg (A.mul b x)))
              (A.add (A.mul x b) (A.neg (A.smul (χ.val x) b))) := by
        rw [alg_add_neg_cancel, A.zero_add]
    _ = A.add (A.add (A.mul b x) (A.neg (A.smul (χ.val x) b)))
              (A.add (A.mul x b) (A.neg (A.mul b x))) := by
        rw [A.add_assoc, A.add_assoc]
        congr 1
        rw [A.add_comm (A.neg (A.mul b x)),
          A.add_comm (A.mul x b) (A.neg (A.smul (χ.val x) b)), A.add_assoc]

lemma alg_mul_shifted_left {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (x b : A.carrier) :
    A.mul b (shiftedElem χ x) =
      A.add (A.mul (shiftedElem χ x) b) (A.neg (algComm A x b)) := by
  have h := alg_shifted_mul_right χ x b
  apply alg_add_right_cancel A (c := algComm A x b)
  rw [A.add_assoc, A.neg_add_cancel, A.add_zero, h]

end AlgHelpers

/-! ## Part 1: Left and Right Whittaker Reduction -/

section Part1

lemma leftWhitIdeal_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (A.neg u) := by
  induction hu with
  | zero =>
    rw [alg_neg_zero]
    exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [← alg_neg_mul]
    exact LeftWhitIdeal.gen (A.neg a) x hx
  | add _ _ ih1 ih2 =>
    rw [alg_neg_add]
    exact LeftWhitIdeal.add ih1 ih2

lemma leftWhitIdeal_mul_left {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (b : A.carrier) {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (A.mul b u) := by
  induction hu with
  | zero =>
    rw [alg_mul_zero]
    exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [← A.mul_assoc]
    exact LeftWhitIdeal.gen (A.mul b a) x hx
  | add _ _ ih1 ih2 =>
    rw [A.left_distrib]
    exact LeftWhitIdeal.add ih1 ih2

lemma leftWhitIdeal_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (c : k) {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (A.smul c u) := by
  have h : A.smul c u = A.mul (A.smul c A.one) u := by
    rw [A.smul_mul_left, A.one_mul]
  rw [h]
  exact leftWhitIdeal_mul_left χ (A.smul c A.one) hu

lemma leftWhitIdeal_mul_right_norm {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {u b : A.carrier} (hu : LeftWhitIdeal χ u) (hb : LeftWhitNorm χ b) :
    LeftWhitIdeal χ (A.mul u b) := by
  induction hu with
  | zero =>
    rw [alg_zero_mul]
    exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [A.mul_assoc, alg_shifted_mul_right χ x b, A.left_distrib, ← A.mul_assoc]
    exact LeftWhitIdeal.add (LeftWhitIdeal.gen (A.mul a b) x hx)
      (leftWhitIdeal_mul_left χ a (hb x hx))
  | add _ _ ih1 ih2 =>
    rw [A.right_distrib]
    exact LeftWhitIdeal.add ih1 ih2

lemma leftWhitNorm_zero {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : LeftWhitNorm χ A.zero := by
  intro x _
  rw [alg_comm_zero_right]
  exact LeftWhitIdeal.zero

lemma leftWhitNorm_one {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : LeftWhitNorm χ A.one := by
  intro x _
  rw [alg_comm_one_right]
  exact LeftWhitIdeal.zero

lemma leftWhitNorm_add {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a b : A.carrier} (ha : LeftWhitNorm χ a) (hb : LeftWhitNorm χ b) :
    LeftWhitNorm χ (A.add a b) := by
  intro x hx
  rw [alg_comm_add_right]
  exact LeftWhitIdeal.add (ha x hx) (hb x hx)

lemma leftWhitNorm_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a : A.carrier} (ha : LeftWhitNorm χ a) :
    LeftWhitNorm χ (A.neg a) := by
  intro x hx
  rw [alg_comm_neg_right]
  exact leftWhitIdeal_neg χ (ha x hx)

lemma leftWhitNorm_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (c : k) {a : A.carrier} (ha : LeftWhitNorm χ a) :
    LeftWhitNorm χ (A.smul c a) := by
  intro x hx
  rw [alg_comm_smul_right]
  exact leftWhitIdeal_smul χ c (ha x hx)

lemma leftWhitNorm_mul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a b : A.carrier} (ha : LeftWhitNorm χ a) (hb : LeftWhitNorm χ b) :
    LeftWhitNorm χ (A.mul a b) := by
  intro x hx
  rw [alg_comm_mul_right]
  exact LeftWhitIdeal.add (leftWhitIdeal_mul_right_norm χ (ha x hx) hb)
    (leftWhitIdeal_mul_left χ a (hb x hx))

lemma leftWhitRel_add {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a1 a2 b1 b2 : Subtype (LeftWhitNorm χ)}
    (h1 : leftWhitRel χ a1 b1) (h2 : leftWhitRel χ a2 b2) :
    LeftWhitIdeal χ (A.add (A.add a1.1 a2.1) (A.neg (A.add b1.1 b2.1))) := by
  rw [alg_sub_add_sub_pair]
  exact LeftWhitIdeal.add h1 h2

lemma leftWhitRel_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a b : Subtype (LeftWhitNorm χ)} (h : leftWhitRel χ a b) :
    LeftWhitIdeal χ (A.add (A.neg a.1) (A.neg (A.neg b.1))) := by
  rw [← alg_neg_add]
  exact leftWhitIdeal_neg χ h

lemma leftWhitRel_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (c : k) {a b : Subtype (LeftWhitNorm χ)} (h : leftWhitRel χ a b) :
    LeftWhitIdeal χ (A.add (A.smul c a.1) (A.neg (A.smul c b.1))) := by
  rw [alg_smul_sub]
  exact leftWhitIdeal_smul χ c h

lemma leftWhitRel_mul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a1 a2 b1 b2 : Subtype (LeftWhitNorm χ)}
    (h1 : leftWhitRel χ a1 b1) (h2 : leftWhitRel χ a2 b2) :
    LeftWhitIdeal χ (A.add (A.mul a1.1 a2.1) (A.neg (A.mul b1.1 b2.1))) := by
  rw [alg_mul_sub_mul]
  exact LeftWhitIdeal.add (leftWhitIdeal_mul_right_norm χ h1 a2.2)
    (leftWhitIdeal_mul_left χ b1.1 h2)

def mkLeftW {k : Type} [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m) :
    AssocAlg k where
  carrier := LeftWCarrier χ
  zero := Quot.mk (leftWhitRel χ) ⟨A.zero, leftWhitNorm_zero χ⟩
  one := Quot.mk (leftWhitRel χ) ⟨A.one, leftWhitNorm_one χ⟩
  add := Quot.lift₂
    (fun a b => Quot.mk (leftWhitRel χ) ⟨A.add a.1 b.1, leftWhitNorm_add χ a.2 b.2⟩)
    (fun a b1 b2 hb => Quot.sound (leftWhitRel_add χ (by
      show LeftWhitIdeal χ (A.add a.1 (A.neg a.1))
      rw [alg_sub_self]; exact LeftWhitIdeal.zero) hb))
    (fun a1 a2 b ha => Quot.sound (leftWhitRel_add χ ha (by
      show LeftWhitIdeal χ (A.add b.1 (A.neg b.1))
      rw [alg_sub_self]; exact LeftWhitIdeal.zero)))
  neg := Quot.lift
    (fun a => Quot.mk (leftWhitRel χ) ⟨A.neg a.1, leftWhitNorm_neg χ a.2⟩)
    (fun _ _ h => Quot.sound (leftWhitRel_neg χ h))
  mul := Quot.lift₂
    (fun a b => Quot.mk (leftWhitRel χ) ⟨A.mul a.1 b.1, leftWhitNorm_mul χ a.2 b.2⟩)
    (fun a b1 b2 hb => Quot.sound (leftWhitRel_mul χ (by
      show LeftWhitIdeal χ (A.add a.1 (A.neg a.1))
      rw [alg_sub_self]; exact LeftWhitIdeal.zero) hb))
    (fun a1 a2 b ha => Quot.sound (leftWhitRel_mul χ ha (by
      show LeftWhitIdeal χ (A.add b.1 (A.neg b.1))
      rw [alg_sub_self]; exact LeftWhitIdeal.zero)))
  smul c := Quot.lift
    (fun a => Quot.mk (leftWhitRel χ) ⟨A.smul c a.1, leftWhitNorm_smul χ c a.2⟩)
    (fun _ _ h => Quot.sound (leftWhitRel_smul χ c h))
  add_assoc := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.1 b.1 c.1))
  zero_add := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.1))
  add_zero := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_zero a.1))
  neg_add_cancel := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.neg_add_cancel a.1))
  add_comm := Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.1 b.1))
  mul_assoc := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.mul_assoc a.1 b.1 c.1))
  one_mul := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.one_mul a.1))
  mul_one := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.mul_one a.1))
  left_distrib := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.left_distrib a.1 b.1 c.1))
  right_distrib := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.right_distrib a.1 b.1 c.1))
  smul_add := fun c => Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.smul_add c a.1 b.1))
  add_smul := fun c d => Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_smul c d a.1))
  mul_smul := fun c d => Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.mul_smul c d a.1))
  one_smul := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.one_smul a.1))
  smul_mul_left := fun c => Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_left c a.1 b.1))
  smul_mul_right := fun c => Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_right c a.1 b.1))

lemma rightWhitIdeal_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {u : A.carrier} (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.neg u) := by
  induction hu with
  | zero =>
    rw [alg_neg_zero]
    exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [← alg_mul_neg]
    exact RightWhitIdeal.gen x (A.neg a) hx
  | add _ _ ih1 ih2 =>
    rw [alg_neg_add]
    exact RightWhitIdeal.add ih1 ih2

lemma rightWhitIdeal_mul_right {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (b : A.carrier) {u : A.carrier} (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.mul u b) := by
  induction hu with
  | zero =>
    rw [alg_zero_mul]
    exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [A.mul_assoc]
    exact RightWhitIdeal.gen x (A.mul a b) hx
  | add _ _ ih1 ih2 =>
    rw [A.right_distrib]
    exact RightWhitIdeal.add ih1 ih2

lemma rightWhitIdeal_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (c : k) {u : A.carrier} (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.smul c u) := by
  have h : A.smul c u = A.mul u (A.smul c A.one) := by
    rw [A.smul_mul_right, A.mul_one]
  rw [h]
  exact rightWhitIdeal_mul_right χ (A.smul c A.one) hu

lemma rightWhitIdeal_mul_left_norm {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {b u : A.carrier} (hb : RightWhitNorm χ b) (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.mul b u) := by
  induction hu with
  | zero =>
    rw [alg_mul_zero]
    exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [← A.mul_assoc, alg_mul_shifted_left χ x b, A.right_distrib, A.mul_assoc]
    exact RightWhitIdeal.add (RightWhitIdeal.gen x (A.mul b a) hx)
      (rightWhitIdeal_mul_right χ a (rightWhitIdeal_neg χ (hb x hx)))
  | add _ _ ih1 ih2 =>
    rw [A.left_distrib]
    exact RightWhitIdeal.add ih1 ih2

lemma rightWhitNorm_zero {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : RightWhitNorm χ A.zero := by
  intro x _
  rw [alg_comm_zero_right]
  exact RightWhitIdeal.zero

lemma rightWhitNorm_one {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : RightWhitNorm χ A.one := by
  intro x _
  rw [alg_comm_one_right]
  exact RightWhitIdeal.zero

lemma rightWhitNorm_add {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a b : A.carrier} (ha : RightWhitNorm χ a) (hb : RightWhitNorm χ b) :
    RightWhitNorm χ (A.add a b) := by
  intro x hx
  rw [alg_comm_add_right]
  exact RightWhitIdeal.add (ha x hx) (hb x hx)

lemma rightWhitNorm_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a : A.carrier} (ha : RightWhitNorm χ a) :
    RightWhitNorm χ (A.neg a) := by
  intro x hx
  rw [alg_comm_neg_right]
  exact rightWhitIdeal_neg χ (ha x hx)

lemma rightWhitNorm_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (c : k) {a : A.carrier} (ha : RightWhitNorm χ a) :
    RightWhitNorm χ (A.smul c a) := by
  intro x hx
  rw [alg_comm_smul_right]
  exact rightWhitIdeal_smul χ c (ha x hx)

lemma rightWhitNorm_mul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a b : A.carrier} (ha : RightWhitNorm χ a) (hb : RightWhitNorm χ b) :
    RightWhitNorm χ (A.mul a b) := by
  intro x hx
  rw [alg_comm_mul_right]
  exact RightWhitIdeal.add (rightWhitIdeal_mul_right χ b (ha x hx))
    (rightWhitIdeal_mul_left_norm χ ha (hb x hx))

lemma rightWhitRel_add {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a1 a2 b1 b2 : Subtype (RightWhitNorm χ)}
    (h1 : rightWhitRel χ a1 b1) (h2 : rightWhitRel χ a2 b2) :
    RightWhitIdeal χ (A.add (A.add a1.1 a2.1) (A.neg (A.add b1.1 b2.1))) := by
  rw [alg_sub_add_sub_pair]
  exact RightWhitIdeal.add h1 h2

lemma rightWhitRel_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a b : Subtype (RightWhitNorm χ)} (h : rightWhitRel χ a b) :
    RightWhitIdeal χ (A.add (A.neg a.1) (A.neg (A.neg b.1))) := by
  rw [← alg_neg_add]
  exact rightWhitIdeal_neg χ h

lemma rightWhitRel_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (c : k) {a b : Subtype (RightWhitNorm χ)} (h : rightWhitRel χ a b) :
    RightWhitIdeal χ (A.add (A.smul c a.1) (A.neg (A.smul c b.1))) := by
  rw [alg_smul_sub]
  exact rightWhitIdeal_smul χ c h

lemma rightWhitRel_mul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) {a1 a2 b1 b2 : Subtype (RightWhitNorm χ)}
    (h1 : rightWhitRel χ a1 b1) (h2 : rightWhitRel χ a2 b2) :
    RightWhitIdeal χ (A.add (A.mul a1.1 a2.1) (A.neg (A.mul b1.1 b2.1))) := by
  rw [alg_mul_sub_mul]
  exact RightWhitIdeal.add (rightWhitIdeal_mul_right χ a2.1 h1)
    (rightWhitIdeal_mul_left_norm χ b1.2 h2)

def mkRightW {k : Type} [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m) :
    AssocAlg k where
  carrier := RightWCarrier χ
  zero := Quot.mk (rightWhitRel χ) ⟨A.zero, rightWhitNorm_zero χ⟩
  one := Quot.mk (rightWhitRel χ) ⟨A.one, rightWhitNorm_one χ⟩
  add := Quot.lift₂
    (fun a b => Quot.mk (rightWhitRel χ) ⟨A.add a.1 b.1, rightWhitNorm_add χ a.2 b.2⟩)
    (fun a b1 b2 hb => Quot.sound (rightWhitRel_add χ (by
      show RightWhitIdeal χ (A.add a.1 (A.neg a.1))
      rw [alg_sub_self]; exact RightWhitIdeal.zero) hb))
    (fun a1 a2 b ha => Quot.sound (rightWhitRel_add χ ha (by
      show RightWhitIdeal χ (A.add b.1 (A.neg b.1))
      rw [alg_sub_self]; exact RightWhitIdeal.zero)))
  neg := Quot.lift
    (fun a => Quot.mk (rightWhitRel χ) ⟨A.neg a.1, rightWhitNorm_neg χ a.2⟩)
    (fun _ _ h => Quot.sound (rightWhitRel_neg χ h))
  mul := Quot.lift₂
    (fun a b => Quot.mk (rightWhitRel χ) ⟨A.mul a.1 b.1, rightWhitNorm_mul χ a.2 b.2⟩)
    (fun a b1 b2 hb => Quot.sound (rightWhitRel_mul χ (by
      show RightWhitIdeal χ (A.add a.1 (A.neg a.1))
      rw [alg_sub_self]; exact RightWhitIdeal.zero) hb))
    (fun a1 a2 b ha => Quot.sound (rightWhitRel_mul χ ha (by
      show RightWhitIdeal χ (A.add b.1 (A.neg b.1))
      rw [alg_sub_self]; exact RightWhitIdeal.zero)))
  smul c := Quot.lift
    (fun a => Quot.mk (rightWhitRel χ) ⟨A.smul c a.1, rightWhitNorm_smul χ c a.2⟩)
    (fun _ _ h => Quot.sound (rightWhitRel_smul χ c h))
  add_assoc := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.1 b.1 c.1))
  zero_add := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.1))
  add_zero := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_zero a.1))
  neg_add_cancel := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.neg_add_cancel a.1))
  add_comm := Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.1 b.1))
  mul_assoc := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.mul_assoc a.1 b.1 c.1))
  one_mul := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.one_mul a.1))
  mul_one := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.mul_one a.1))
  left_distrib := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.left_distrib a.1 b.1 c.1))
  right_distrib := Quot.ind fun a => Quot.ind fun b => Quot.ind fun c =>
    congrArg (Quot.mk _) (Subtype.ext (A.right_distrib a.1 b.1 c.1))
  smul_add := fun c => Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.smul_add c a.1 b.1))
  add_smul := fun c d => Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.add_smul c d a.1))
  mul_smul := fun c d => Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.mul_smul c d a.1))
  one_smul := Quot.ind fun a =>
    congrArg (Quot.mk _) (Subtype.ext (A.one_smul a.1))
  smul_mul_left := fun c => Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_left c a.1 b.1))
  smul_mul_right := fun c => Quot.ind fun a => Quot.ind fun b =>
    congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_right c a.1 b.1))

lemma part1 :
    ∀ (k : Type) [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m),
      ∃ (WL : AssocAlg k) (WR : AssocAlg k)
        (hL : WL.carrier = LeftWCarrier χ) (hR : WR.carrier = RightWCarrier χ),
        (∀ (a b : Subtype (LeftWhitNorm χ)) (hab : LeftWhitNorm χ (A.mul a.1 b.1)),
          WL.mul (hL.symm ▸ Quot.mk (leftWhitRel χ) a)
                 (hL.symm ▸ Quot.mk (leftWhitRel χ) b) =
            (hL.symm ▸ Quot.mk (leftWhitRel χ) ⟨A.mul a.1 b.1, hab⟩)) ∧
        (∀ (a b : Subtype (RightWhitNorm χ)) (hab : RightWhitNorm χ (A.mul a.1 b.1)),
          WR.mul (hR.symm ▸ Quot.mk (rightWhitRel χ) a)
                 (hR.symm ▸ Quot.mk (rightWhitRel χ) b) =
            (hR.symm ▸ Quot.mk (rightWhitRel χ) ⟨A.mul a.1 b.1, hab⟩)) := by
  intro k _ A m χ
  exact ⟨mkLeftW A m χ, mkRightW A m χ, rfl, rfl,
    fun a b hab => rfl, fun a b hab => rfl⟩

end Part1

/-! ## Part 2a and 2b: Twisted Cartan Anti-Involution and Descent -/

section Part2

lemma lie_add_neg_cancel {k : Type} [Field k] (g : LieAlg k) (a : g.carrier) :
    g.add a (g.neg a) = g.zero := by
  rw [g.add_comm, g.neg_add_cancel]

lemma lie_add_right_cancel {k : Type} [Field k] (g : LieAlg k) {a b c : g.carrier}
    (h : g.add a c = g.add b c) : a = b := by
  have h1 := congrArg (fun t => g.add t (g.neg c)) h
  rw [g.add_assoc, g.add_assoc, lie_add_neg_cancel, g.add_zero, g.add_zero] at h1
  exact h1

lemma lie_eq_neg_of_add_eq_zero {k : Type} [Field k] (g : LieAlg k) {a b : g.carrier}
    (h : g.add a b = g.zero) : a = g.neg b := by
  apply lie_add_right_cancel g (c := b)
  rw [h, g.neg_add_cancel]

lemma lie_bracket_zero_right {k : Type} [Field k] (g : LieAlg k) (a : g.carrier) :
    g.bracket a g.zero = g.zero := by
  apply lie_add_right_cancel g (c := g.bracket a g.zero)
  rw [← g.bracket_add_right, g.zero_add, g.zero_add]

lemma lie_bracket_neg_right {k : Type} [Field k] (g : LieAlg k) (a b : g.carrier) :
    g.bracket a (g.neg b) = g.neg (g.bracket a b) := by
  apply lie_eq_neg_of_add_eq_zero g
  rw [← g.bracket_add_right, g.neg_add_cancel, lie_bracket_zero_right]

lemma lie_bracket_antisymm {k : Type} [Field k] (g : LieAlg k) (a b : g.carrier) :
    g.bracket a b = g.neg (g.bracket b a) := by
  apply lie_eq_neg_of_add_eq_zero g
  have h := g.bracket_self (g.add a b)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
    g.bracket_self a, g.bracket_self b, g.zero_add, g.add_zero] at h
  exact h

lemma part2a :
    ∀ (k : Type) [Field k] (g : LieAlg k) (T : Sl2Triple g) (C : CartanWeylData g T),
      ∃ τ : LieAntiInv g,
        (∀ x, τ.fn x = C.w0.fn (C.sigma.fn x)) ∧
        τ.fn T.e = T.e ∧
        τ.fn T.f = T.f ∧
        τ.fn T.h = g.neg T.h ∧
        (∀ (j : k) (x : g.carrier),
          g.bracket T.h x = g.smul j x → g.bracket T.h (τ.fn x) = g.smul j (τ.fn x)) ∧
        (∀ x, C.form T.e (τ.fn x) = C.form T.e x) := by
  intro k _ g T C
  refine ⟨{
    fn := fun x => C.w0.fn (C.sigma.fn x)
    map_add := fun a b => by rw [C.sigma.map_add, C.w0.map_add]
    map_smul := fun c a => by rw [C.sigma.map_smul, C.w0.map_smul]
    map_bracket := fun a b => by rw [C.sigma.map_bracket, C.w0.map_bracket]
    invol := fun x => by rw [C.comm_w0_sigma x, C.sigma.invol, C.w0_invol]
  }, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [C.sigma_e, C.w0_f]
  · dsimp only; rw [C.sigma_f, C.w0_e]
  · dsimp only; rw [C.sigma_h, C.w0_h]
  · intro j x hx
    dsimp only
    have h1 : C.w0.fn (C.sigma.fn (g.bracket T.h x)) =
        g.smul j (C.w0.fn (C.sigma.fn x)) := by
      rw [hx, C.sigma.map_smul, C.w0.map_smul]
    rw [C.sigma.map_bracket, C.w0.map_bracket, C.sigma_h, C.w0_h,
      lie_bracket_neg_right, lie_bracket_antisymm g (C.w0.fn (C.sigma.fn x)) T.h] at h1
    have hneg : ∀ u : g.carrier, g.neg (g.neg u) = u := fun u => by
      symm; apply lie_eq_neg_of_add_eq_zero g; rw [lie_add_neg_cancel]
    rw [hneg] at h1
    exact h1
  · intro x
    dsimp only
    calc C.form T.e (C.w0.fn (C.sigma.fn x))
        = C.form (C.w0.fn T.e) (C.w0.fn (C.w0.fn (C.sigma.fn x))) := (C.form_w0 _ _).symm
      _ = C.form T.f (C.sigma.fn x) := by rw [C.w0_e, C.w0_invol]
      _ = C.form (C.sigma.fn T.f) (C.sigma.fn (C.sigma.fn x)) := (C.form_sigma _ _).symm
      _ = C.form T.e x := by rw [C.sigma_f, C.sigma.invol]

lemma antiHom_map_zero {k : Type} [Field k] {A B : AssocAlg k} (f : AlgAntiHom A B) :
    f.fn A.zero = B.zero := by
  apply alg_add_right_cancel B (c := f.fn A.zero)
  rw [← f.map_add, A.zero_add, B.zero_add]

lemma antiHom_map_neg {k : Type} [Field k] {A B : AssocAlg k} (f : AlgAntiHom A B)
    (a : A.carrier) : f.fn (A.neg a) = B.neg (f.fn a) := by
  apply alg_eq_neg_of_add_eq_zero B
  rw [← f.map_add, A.neg_add_cancel, antiHom_map_zero]

lemma antiInv_shiftedElem {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {x : A.carrier} (hx : m.mem x) :
    τ.fn (shiftedElem χ x) = shiftedElem χ (τ.fn x) := by
  simp only [shiftedElem, τ.map_add, antiHom_map_neg τ.toAlgAntiHom, τ.map_smul, τ.map_one,
    hχ hx]

lemma antiInv_left_to_right_ideal {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    RightWhitIdeal χ (τ.fn u) := by
  induction hu with
  | zero =>
    rw [antiHom_map_zero τ.toAlgAntiHom]
    exact RightWhitIdeal.zero
  | gen a x hx =>
    rw [τ.map_mul, antiInv_shiftedElem χ τ hχ hx]
    exact RightWhitIdeal.gen (τ.fn x) (τ.fn a) (hm hx)
  | add _ _ ih1 ih2 =>
    rw [τ.map_add]
    exact RightWhitIdeal.add ih1 ih2

lemma antiInv_right_to_left_ideal {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {u : A.carrier} (hu : RightWhitIdeal χ u) :
    LeftWhitIdeal χ (τ.fn u) := by
  induction hu with
  | zero =>
    rw [antiHom_map_zero τ.toAlgAntiHom]
    exact LeftWhitIdeal.zero
  | gen x a hx =>
    rw [τ.map_mul, antiInv_shiftedElem χ τ hχ hx]
    exact LeftWhitIdeal.gen (τ.fn a) (τ.fn x) (hm hx)
  | add _ _ ih1 ih2 =>
    rw [τ.map_add]
    exact LeftWhitIdeal.add ih1 ih2

lemma antiInv_comm_rel {k : Type} [Field k] (A : AssocAlg k) (τ : AlgAntiInv A)
    (x a : A.carrier) :
    algComm A x (τ.fn a) = A.neg (τ.fn (algComm A (τ.fn x) a)) := by
  simp only [algComm, τ.map_add, antiHom_map_neg τ.toAlgAntiHom, τ.map_mul, τ.invol,
    alg_neg_sub]

lemma antiInv_left_to_right_norm {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {a : A.carrier} (ha : LeftWhitNorm χ a) :
    RightWhitNorm χ (τ.fn a) := by
  intro x hx
  rw [antiInv_comm_rel]
  exact rightWhitIdeal_neg χ (antiInv_left_to_right_ideal χ τ hm hχ (ha (τ.fn x) (hm hx)))

lemma antiInv_right_to_left_norm {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {a : A.carrier} (ha : RightWhitNorm χ a) :
    LeftWhitNorm χ (τ.fn a) := by
  intro x hx
  rw [antiInv_comm_rel]
  exact leftWhitIdeal_neg χ (antiInv_right_to_left_ideal χ τ hm hχ (ha (τ.fn x) (hm hx)))

def mkTauLR {k : Type} [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m)
    (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) :
    AlgAntiHom (mkLeftW A m χ) (mkRightW A m χ) where
  fn := (Quot.lift
    (fun (a : Subtype (LeftWhitNorm χ)) =>
      Quot.mk (rightWhitRel χ) ⟨τ.fn a.1, antiInv_left_to_right_norm χ τ hm hχ a.2⟩)
    (fun a b h => Quot.sound (by
      show RightWhitIdeal χ (A.add (τ.fn a.1) (A.neg (τ.fn b.1)))
      rw [← antiHom_map_neg τ.toAlgAntiHom, ← τ.map_add]
      exact antiInv_left_to_right_ideal χ τ hm hχ h)) : LeftWCarrier χ → RightWCarrier χ)
  map_one := congrArg (Quot.mk _) (Subtype.ext τ.map_one)
  map_add := by
    change ∀ a b : LeftWCarrier χ, _
    exact Quot.ind fun a => Quot.ind fun b =>
      congrArg (Quot.mk _) (Subtype.ext (τ.map_add a.1 b.1))
  map_mul := by
    change ∀ a b : LeftWCarrier χ, _
    exact Quot.ind fun a => Quot.ind fun b =>
      congrArg (Quot.mk _) (Subtype.ext (τ.map_mul a.1 b.1))
  map_smul := fun c => by
    change ∀ a : LeftWCarrier χ, _
    exact Quot.ind fun a =>
      congrArg (Quot.mk _) (Subtype.ext (τ.map_smul c a.1))

def mkTauRL {k : Type} [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m)
    (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) :
    AlgAntiHom (mkRightW A m χ) (mkLeftW A m χ) where
  fn := (Quot.lift
    (fun (a : Subtype (RightWhitNorm χ)) =>
      Quot.mk (leftWhitRel χ) ⟨τ.fn a.1, antiInv_right_to_left_norm χ τ hm hχ a.2⟩)
    (fun a b h => Quot.sound (by
      show LeftWhitIdeal χ (A.add (τ.fn a.1) (A.neg (τ.fn b.1)))
      rw [← antiHom_map_neg τ.toAlgAntiHom, ← τ.map_add]
      exact antiInv_right_to_left_ideal χ τ hm hχ h)) : RightWCarrier χ → LeftWCarrier χ)
  map_one := congrArg (Quot.mk _) (Subtype.ext τ.map_one)
  map_add := by
    change ∀ a b : RightWCarrier χ, _
    exact Quot.ind fun a => Quot.ind fun b =>
      congrArg (Quot.mk _) (Subtype.ext (τ.map_add a.1 b.1))
  map_mul := by
    change ∀ a b : RightWCarrier χ, _
    exact Quot.ind fun a => Quot.ind fun b =>
      congrArg (Quot.mk _) (Subtype.ext (τ.map_mul a.1 b.1))
  map_smul := fun c => by
    change ∀ a : RightWCarrier χ, _
    exact Quot.ind fun a =>
      congrArg (Quot.mk _) (Subtype.ext (τ.map_smul c a.1))

lemma part2b :
    ∀ (k : Type) [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m)
      (τ : AlgAntiInv A),
      (∀ {x}, m.mem x → m.mem (τ.fn x)) →
      (∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) →
      ∃ (WL WR : AssocAlg k)
        (tauLR : AlgAntiHom WL WR) (tauRL : AlgAntiHom WR WL),
        WL.carrier = LeftWCarrier χ ∧
        WR.carrier = RightWCarrier χ ∧
        (∀ u, tauRL.fn (tauLR.fn u) = u) ∧
        (∀ v, tauLR.fn (tauRL.fn v) = v) ∧
        (∀ (ψ : AlgHom WR WL) (ψInv : AlgHom WL WR),
          (∀ v, ψInv.fn (ψ.fn v) = v) →
          (∀ u, ψ.fn (ψInv.fn u) = u) →
          (∀ u, tauLR.fn (ψ.fn (tauLR.fn u)) = ψInv.fn u) →
          ∃ ς : AlgAntiInv WL, ∀ u, ς.fn u = ψ.fn (tauLR.fn u)) := by
  intro k _ A m χ τ hm hχ
  let WL := mkLeftW A m χ
  let WR := mkRightW A m χ
  let tauLR := mkTauLR A m χ τ hm hχ
  let tauRL := mkTauRL A m χ τ hm hχ
  refine ⟨WL, WR, tauLR, tauRL, rfl, rfl, ?_, ?_, ?_⟩
  · change ∀ u : LeftWCarrier χ, _
    exact Quot.ind fun a => congrArg (Quot.mk _) (Subtype.ext (τ.invol a.1))
  · change ∀ v : RightWCarrier χ, _
    exact Quot.ind fun a => congrArg (Quot.mk _) (Subtype.ext (τ.invol a.1))
  · intro ψ ψInv _ hψ2 hcompat
    refine ⟨{
      fn := fun u => ψ.fn (tauLR.fn u)
      map_one := by rw [tauLR.map_one, ψ.map_one]
      map_add := fun a b => by rw [tauLR.map_add, ψ.map_add]
      map_mul := fun a b => by rw [tauLR.map_mul, ψ.map_mul]
      map_smul := fun c a => by rw [tauLR.map_smul, ψ.map_smul]
      invol := fun u => by rw [hcompat u, hψ2 u]
    }, fun _ => rfl⟩

end Part2

/-! ## Part 3: Verma Modules and Contravariant Shapovalov Form -/

section Part3

lemma ideal_neg {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) {u : W.carrier} (hu : D.ideal u) :
    D.ideal (W.neg u) := by
  have h : W.neg u = W.smul (-1 : k) u := by
    symm
    apply alg_eq_neg_of_add_eq_zero W
    calc W.add (W.smul (-1 : k) u) u
        = W.add (W.smul (-1 : k) u) (W.smul 1 u) := by rw [W.one_smul]
      _ = W.smul ((-1 : k) + 1) u := (W.add_smul (-1) 1 u).symm
      _ = W.zero := by rw [neg_add_cancel, alg_zero_smul]
  rw [h]
  exact D.ideal_smul (-1) hu

lemma vermaRel_refl {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (u : W.carrier) : vermaRel D u u := by
  show D.ideal (W.add u (W.neg u))
  rw [alg_sub_self]
  exact D.ideal_zero

lemma vermaRel_symm {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) {u v : W.carrier} (h : vermaRel D u v) : vermaRel D v u := by
  show D.ideal (W.add v (W.neg u))
  rw [← alg_neg_sub]
  exact ideal_neg D h

lemma vermaRel_add {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) {u1 u2 v1 v2 : W.carrier}
    (h1 : vermaRel D u1 v1) (h2 : vermaRel D u2 v2) :
    vermaRel D (W.add u1 u2) (W.add v1 v2) := by
  show D.ideal (W.add (W.add u1 u2) (W.neg (W.add v1 v2)))
  rw [alg_sub_add_sub_pair]
  exact D.ideal_add h1 h2

lemma vermaRel_smul {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (c : k) {u v : W.carrier} (h : vermaRel D u v) :
    vermaRel D (W.smul c u) (W.smul c v) := by
  show D.ideal (W.add (W.smul c u) (W.neg (W.smul c v)))
  rw [alg_smul_sub]
  exact D.ideal_smul c h

lemma vermaRel_mul_left {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (a : W.carrier) {u v : W.carrier} (h : vermaRel D u v) :
    vermaRel D (W.mul a u) (W.mul a v) := by
  show D.ideal (W.add (W.mul a u) (W.neg (W.mul a v)))
  rw [← alg_mul_neg, ← W.left_distrib]
  exact D.ideal_mul_left a h

def vermaAct {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (a : W.carrier) : VermaMod D → VermaMod D :=
  Quot.lift (fun u => Quot.mk (vermaRel D) (W.mul a u))
    (fun _ _ h => Quot.sound (vermaRel_mul_left D a h))

def vermaAdd {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) : VermaMod D → VermaMod D → VermaMod D :=
  Quot.lift₂ (fun u v => Quot.mk (vermaRel D) (W.add u v))
    (fun u _ _ h => Quot.sound (vermaRel_add D (vermaRel_refl D u) h))
    (fun _ _ v h => Quot.sound (vermaRel_add D h (vermaRel_refl D v)))

def vermaSmul {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (c : k) : VermaMod D → VermaMod D :=
  Quot.lift (fun u => Quot.mk (vermaRel D) (W.smul c u))
    (fun _ _ h => Quot.sound (vermaRel_smul D c h))

lemma hc_zero {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) : D.hc W.zero = 0 :=
  D.hc_ideal D.ideal_zero

lemma hc_neg {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (a : W.carrier) : D.hc (W.neg a) = - D.hc a := by
  have h : D.hc (W.neg a) + D.hc a = 0 := by
    rw [← D.hc_add, W.neg_add_cancel, hc_zero]
  calc D.hc (W.neg a) = (D.hc (W.neg a) + D.hc a) - D.hc a := by ring
    _ = - D.hc a := by rw [h]; ring

lemma hc_anti_mul_comm {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (u v : W.carrier) :
    D.hc (W.mul (ς.fn u) v) = D.hc (W.mul (ς.fn v) u) := by
  calc D.hc (W.mul (ς.fn u) v)
      = D.hc (ς.fn (W.mul (ς.fn u) v)) := (D.hc_anti _).symm
    _ = D.hc (W.mul (ς.fn v) u) := by rw [ς.map_mul, ς.invol]

lemma shapovalov_well_def {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) {u1 u2 v1 v2 : W.carrier}
    (hu : vermaRel D u1 u2) (hv : vermaRel D v1 v2) :
    D.hc (W.mul (ς.fn u1) v1) = D.hc (W.mul (ς.fn u2) v2) := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← hc_neg D, ← D.hc_add]
  have hdiff : W.add (W.mul (ς.fn u1) v1) (W.neg (W.mul (ς.fn u2) v2)) =
      W.add (W.mul (ς.fn (W.add u1 (W.neg u2))) v1)
            (W.mul (ς.fn u2) (W.add v1 (W.neg v2))) := by
    rw [ς.map_add, antiHom_map_neg ς.toAlgAntiHom, ← alg_mul_sub_mul]
  rw [hdiff, D.hc_add]
  have h1 : D.hc (W.mul (ς.fn (W.add u1 (W.neg u2))) v1) = 0 := by
    rw [hc_anti_mul_comm]
    exact D.hc_ideal (D.ideal_mul_left (ς.fn v1) hu)
  have h2 : D.hc (W.mul (ς.fn u2) (W.add v1 (W.neg v2))) = 0 :=
    D.hc_ideal (D.ideal_mul_left (ς.fn u2) hv)
  rw [h1, h2, add_zero]

def mkShapovalovForm {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) :
    ContravariantForm D (vermaAct D) (vermaAdd D) (vermaSmul D) where
  pair := Quot.lift₂ (fun u v => D.hc (W.mul (ς.fn u) v))
    (fun u _ _ hv => shapovalov_well_def D (vermaRel_refl D u) hv)
    (fun _ _ v hu => shapovalov_well_def D hu (vermaRel_refl D v))
  add_left := Quot.ind fun x => Quot.ind fun y => Quot.ind fun z => by
    change D.hc (W.mul (ς.fn (W.add x y)) z) =
      D.hc (W.mul (ς.fn x) z) + D.hc (W.mul (ς.fn y) z)
    rw [ς.map_add, W.right_distrib, D.hc_add]
  add_right := Quot.ind fun x => Quot.ind fun y => Quot.ind fun z => by
    change D.hc (W.mul (ς.fn x) (W.add y z)) =
      D.hc (W.mul (ς.fn x) y) + D.hc (W.mul (ς.fn x) z)
    rw [W.left_distrib, D.hc_add]
  smul_left := fun c => Quot.ind fun x => Quot.ind fun y => by
    change D.hc (W.mul (ς.fn (W.smul c x)) y) = c * D.hc (W.mul (ς.fn x) y)
    rw [ς.map_smul, W.smul_mul_left, D.hc_smul]
  smul_right := fun c => Quot.ind fun x => Quot.ind fun y => by
    change D.hc (W.mul (ς.fn x) (W.smul c y)) = c * D.hc (W.mul (ς.fn x) y)
    rw [W.smul_mul_right, D.hc_smul]
  contravariant := fun w => Quot.ind fun x => Quot.ind fun y => by
    change D.hc (W.mul (ς.fn (W.mul w x)) y) = D.hc (W.mul (ς.fn x) (W.mul (ς.fn w) y))
    rw [ς.map_mul, W.mul_assoc]

lemma vermaAct_mk {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (a u : W.carrier) :
    vermaAct D a (Quot.mk (vermaRel D) u) = Quot.mk (vermaRel D) (W.mul a u) := rfl

lemma mkShapovalovForm_pair {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (u v : W.carrier) :
    (mkShapovalovForm D).pair (Quot.mk (vermaRel D) u) (Quot.mk (vermaRel D) v) =
      D.hc (W.mul (ς.fn u) v) := rfl

lemma part3 :
    ∀ (k : Type) [Field k] (W : AssocAlg k) (ς : AlgAntiInv W) (D : VermaHCData W ς),
      ∃ (act : W.carrier → VermaMod D → VermaMod D)
        (mAdd : VermaMod D → VermaMod D → VermaMod D)
        (mSmul : k → VermaMod D → VermaMod D)
        (B : ContravariantForm D act mAdd mSmul),
        (∀ a u, act a (Quot.mk (vermaRel D) u) = Quot.mk (vermaRel D) (W.mul a u)) ∧
        B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 ∧
        (∀ x y, B.pair x y = B.pair y x) ∧
        (∀ B' : ContravariantForm D act mAdd mSmul,
          B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 →
          ∀ x y, B'.pair x y = B.pair x y) ∧
        (let rad : VermaMod D → Prop := fun x => ∀ y, B.pair x y = 0
         ¬ rad (Quot.mk (vermaRel D) W.one) ∧
         (∀ x y, rad x → rad y → rad (mAdd x y)) ∧
         (∀ c x, rad x → rad (mSmul c x)) ∧
         (∀ w x, rad x → rad (act w x)) ∧
         (∀ (N : VermaMod D → Prop),
           (∀ w x, N x → N (act w x)) →
           (∀ u, N (Quot.mk (vermaRel D) u) → D.hc u = 0) →
           ∀ x, N x → rad x)) := by
  intro k _ W ς D
  let act := vermaAct D
  let mAdd := vermaAdd D
  let mSmul := vermaSmul D
  let B := mkShapovalovForm D
  refine ⟨act, mAdd, mSmul, B, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · change (mkShapovalovForm D).pair (Quot.mk (vermaRel D) W.one)
        (Quot.mk (vermaRel D) W.one) = 1
    rw [mkShapovalovForm_pair, ς.map_one, W.one_mul, D.hc_one]
  · have hsymmAll : ∀ x y, B.pair x y = B.pair y x :=
      Quot.ind fun u => Quot.ind fun v => hc_anti_mul_comm D u v
    exact hsymmAll
  · intro B' hB1
    have hzeroL : ∀ z, B'.pair (Quot.mk (vermaRel D) W.zero) z = 0 := fun z => by
      have hz : Quot.mk (vermaRel D) W.zero = mSmul 0 (Quot.mk (vermaRel D) W.zero) := by
        dsimp only [mSmul, vermaSmul]
        rw [alg_zero_smul]
      rw [hz, B'.smul_left, zero_mul]
    have hzeroR : ∀ z, B'.pair z (Quot.mk (vermaRel D) W.zero) = 0 := fun z => by
      have hz : Quot.mk (vermaRel D) W.zero = mSmul 0 (Quot.mk (vermaRel D) W.zero) := by
        dsimp only [mSmul, vermaSmul]
        rw [alg_zero_smul]
      rw [hz, B'.smul_right, zero_mul]
    have hideal : ∀ {u}, D.ideal u →
        Quot.mk (vermaRel D) u = Quot.mk (vermaRel D) W.zero := fun {u} hu =>
      Quot.sound (by
        show D.ideal (W.add u (W.neg W.zero))
        rw [alg_neg_zero, W.add_zero]
        exact hu)
    exact Quot.ind fun u => Quot.ind fun v => by
      have hact_u : Quot.mk (vermaRel D) u = act u (Quot.mk (vermaRel D) W.one) := by
        dsimp only [act, vermaAct]
        rw [W.mul_one]
      have h1 : B'.pair (Quot.mk (vermaRel D) u) (Quot.mk (vermaRel D) v) =
          B'.pair (Quot.mk (vermaRel D) W.one)
                  (Quot.mk (vermaRel D) (W.mul (ς.fn u) v)) := by
        rw [hact_u, B'.contravariant]
        rfl
      rw [h1]
      rcases D.decomp (W.mul (ς.fn u) v) with ⟨u0, v0, hu0, hv0, hw⟩
      have hmk : Quot.mk (vermaRel D) (W.mul (ς.fn u) v) =
          mAdd (mSmul (D.hc (W.mul (ς.fn u) v)) (Quot.mk (vermaRel D) W.one))
               (mAdd (Quot.mk (vermaRel D) (ς.fn u0)) (Quot.mk (vermaRel D) v0)) := by
        conv_lhs => rw [hw]
        rfl
      rw [hmk, B'.add_right, B'.smul_right, hB1, mul_one, B'.add_right]
      have hsu0 : B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) (ς.fn u0)) = 0 := by
        have hact_su0 : Quot.mk (vermaRel D) (ς.fn u0) =
            act (ς.fn u0) (Quot.mk (vermaRel D) W.one) := by
          dsimp only [act, vermaAct]
          rw [W.mul_one]
        have hact_u0 : Quot.mk (vermaRel D) u0 = act u0 (Quot.mk (vermaRel D) W.one) := by
          dsimp only [act, vermaAct]
          rw [W.mul_one]
        rw [hact_su0, ← B'.contravariant, ← hact_u0, hideal hu0, hzeroL]
      have hv0_eq : B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) v0) = 0 := by
        rw [hideal hv0, hzeroR]
      rw [hsu0, hv0_eq, add_zero, add_zero]
      rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hrad
      have h01 : B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 0 :=
        hrad (Quot.mk (vermaRel D) W.one)
      have h11 : B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 := by
        change (mkShapovalovForm D).pair (Quot.mk (vermaRel D) W.one)
          (Quot.mk (vermaRel D) W.one) = 1
        rw [mkShapovalovForm_pair, ς.map_one, W.one_mul, D.hc_one]
      rw [h11] at h01
      exact one_ne_zero h01
    · intro x y hx hy z
      rw [B.add_left, hx z, hy z, add_zero]
    · intro c x hx z
      rw [B.smul_left, hx z, mul_zero]
    · intro w x hx z
      rw [B.contravariant, hx (act (ς.fn w) z)]
    · intro N hNact hNhc
      exact Quot.ind fun u hNu => Quot.ind fun v => by
        have hsymm : B.pair (Quot.mk (vermaRel D) u) (Quot.mk (vermaRel D) v) =
            D.hc (W.mul (ς.fn v) u) := hc_anti_mul_comm D u v
        rw [hsymm]
        apply hNhc
        exact hNact (ς.fn v) (Quot.mk (vermaRel D) u) hNu

end Part3

/-! ## Part 4a: Explicit sl_3(k) Levi-Principal Witness -/

section Part4a

lemma m3_ext {k : Type} {A B : Fin 3 → Fin 3 → k}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  funext i j
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩ <;>
    first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 |
      exact h20 | exact h21 | exact h22 | omega

lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

def m3Zero (k : Type) [Field k] : Fin 3 → Fin 3 → k := fun _ _ => 0

def m3Add {k : Type} [Field k] (A B : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => A i j + B i j

def m3Neg {k : Type} [Field k] (A : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => - A i j

def m3Smul {k : Type} [Field k] (c : k) (A : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => c * A i j

def m3Mul {k : Type} [Field k] (A B : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def m3Bracket {k : Type} [Field k] (A B : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => m3Mul A B i j - m3Mul B A i j

def gl3LieAlg (k : Type) [Field k] : LieAlg k where
  carrier := Fin 3 → Fin 3 → k
  zero := m3Zero k
  add := m3Add
  neg := m3Neg
  smul := m3Smul
  bracket := m3Bracket
  add_assoc := fun A B C => by funext i j; simp only [m3Add]; ring
  zero_add := fun A => by funext i j; simp only [m3Zero, m3Add]; ring
  add_zero := fun A => by funext i j; simp only [m3Zero, m3Add]; ring
  neg_add_cancel := fun A => by funext i j; simp only [m3Neg, m3Add, m3Zero]; ring
  add_comm := fun A B => by funext i j; simp only [m3Add]; ring
  smul_add := fun c A B => by funext i j; simp only [m3Smul, m3Add]; ring
  add_smul := fun c d A => by funext i j; simp only [m3Smul, m3Add]; ring
  mul_smul := fun c d A => by funext i j; simp only [m3Smul]; ring
  one_smul := fun A => by funext i j; simp only [m3Smul]; ring
  bracket_add_left := fun A B C => by
    funext i j; simp only [m3Bracket, m3Add, m3Mul]; ring
  bracket_add_right := fun A B C => by
    funext i j; simp only [m3Bracket, m3Add, m3Mul]; ring
  bracket_smul_left := fun c A B => by
    funext i j; simp only [m3Bracket, m3Smul, m3Mul]; ring
  bracket_smul_right := fun c A B => by
    funext i j; simp only [m3Bracket, m3Smul, m3Mul]; ring
  bracket_self := fun A => by
    funext i j; simp only [m3Bracket, m3Mul, m3Zero]; ring
  jacobi := fun A B C => by
    funext i j
    simp only [m3Bracket, m3Add, m3Mul, m3Zero]
    ring

def eMat3 {k : Type} [Field k] (a b : Fin 3) : Fin 3 → Fin 3 → k :=
  fun i j => if i = a ∧ j = b then 1 else 0

def hMat3 {k : Type} [Field k] : Fin 3 → Fin 3 → k :=
  fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

def swap01 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

def m3Transpose {k : Type} [Field k] (A : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => A j i

def m3W0 {k : Type} [Field k] (A : Fin 3 → Fin 3 → k) : Fin 3 → Fin 3 → k :=
  fun i j => A (swap01 i) (swap01 j)

def m3TraceForm {k : Type} [Field k] (A B : Fin 3 → Fin 3 → k) : k :=
  m3Mul A B 0 0 + m3Mul A B 1 1 + m3Mul A B 2 2

def gl3Sl2 (k : Type) [Field k] : Sl2Triple (gl3LieAlg k) where
  e := eMat3 0 1
  h := hMat3
  f := eMat3 1 0
  he := by
    apply m3_ext <;>
      simp [gl3LieAlg, m3Bracket, m3Mul, m3Smul, eMat3, hMat3]
  hf := by
    apply m3_ext <;>
      simp [gl3LieAlg, m3Bracket, m3Mul, m3Smul, m3Neg, eMat3, hMat3] <;> ring
  ef := by
    apply m3_ext <;>
      simp [gl3LieAlg, m3Bracket, m3Mul, eMat3, hMat3]

def gl3CartanWeyl (k : Type) [Field k] : CartanWeylData (gl3LieAlg k) (gl3Sl2 k) where
  sigma := {
    fn := m3Transpose
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_bracket := fun A B => by
      funext i j; simp only [gl3LieAlg, m3Bracket, m3Transpose, m3Mul]; ring
    invol := fun _ => rfl
  }
  w0 := {
    fn := m3W0
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_bracket := fun A B => by
      funext i j; simp only [gl3LieAlg, m3Bracket, m3W0, m3Mul, swap01]; ring
  }
  w0_invol := fun A => by
    apply m3_ext <;> simp [m3W0, swap01]
  comm_w0_sigma := fun _ => rfl
  sigma_e := by
    apply m3_ext <;> simp [gl3Sl2, m3Transpose, eMat3]
  sigma_f := by
    apply m3_ext <;> simp [gl3Sl2, m3Transpose, eMat3]
  sigma_h := by
    apply m3_ext <;> simp [gl3Sl2, m3Transpose, hMat3]
  w0_e := by
    apply m3_ext <;> simp [gl3Sl2, m3W0, swap01, eMat3]
  w0_f := by
    apply m3_ext <;> simp [gl3Sl2, m3W0, swap01, eMat3]
  w0_h := by
    apply m3_ext <;> simp [gl3Sl2, gl3LieAlg, m3W0, m3Neg, swap01, hMat3]
  form := m3TraceForm
  form_sigma := fun A B => by
    simp only [m3TraceForm, m3Mul, m3Transpose]; ring
  form_w0 := fun A B => by
    simp only [m3TraceForm, m3Mul, m3W0, swap01]; ring

lemma part4a :
    ∀ (k : Type) [Field k],
      ∃ (g : LieAlg k) (T : Sl2Triple g) (C : CartanWeylData g T)
        (x₁ x₂ : g.carrier),
        x₁ ≠ x₂ ∧
        x₁ ≠ g.zero ∧
        g.bracket T.h x₁ = x₁ ∧
        g.bracket T.h x₂ = x₂ ∧
        C.w0.fn (C.sigma.fn x₁) = x₂ ∧
        C.w0.fn (C.sigma.fn x₂) = x₁ := by
  intro k _
  let x1 : Fin 3 → Fin 3 → k := eMat3 0 2
  let x2 : Fin 3 → Fin 3 → k := eMat3 2 1
  refine ⟨gl3LieAlg k, gl3Sl2 k, gl3CartanWeyl k, x1, x2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h02 : x1 0 2 = x2 0 2 := congrFun (congrFun h 0) 2
    simp only [x1, x2, eMat3] at h02
    have h10 : (1 : k) = 0 := by simpa using h02
    exact one_ne_zero h10
  · intro h
    have h02 : x1 0 2 = (gl3LieAlg k).zero 0 2 := congrFun (congrFun h 0) 2
    simp only [x1, eMat3, gl3LieAlg, m3Zero] at h02
    have h10 : (1 : k) = 0 := by simpa using h02
    exact one_ne_zero h10
  · apply m3_ext <;>
      simp [gl3LieAlg, gl3Sl2, m3Bracket, m3Mul, x1, eMat3, hMat3]
  · apply m3_ext <;>
      simp [gl3LieAlg, gl3Sl2, m3Bracket, m3Mul, x2, eMat3, hMat3]
  · apply m3_ext <;>
      simp [gl3CartanWeyl, m3W0, m3Transpose, swap01, x1, x2, eMat3]
  · apply m3_ext <;>
      simp [gl3CartanWeyl, m3W0, m3Transpose, swap01, x1, x2, eMat3]

end Part4a

/-! ## Part 4b: Explicit Parametric Algebra W_c Witness -/

section Part4b

structure W4 (k : Type) where
  q : k
  p : k
  e : k
  f : k

def w4Alg (k : Type) [Field k] (c : k) : AssocAlg k where
  carrier := W4 k
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 1, 0, 0⟩
  add x y := ⟨x.q + y.q, x.p + y.p, x.e + y.e, x.f + y.f⟩
  neg x := ⟨-x.q, -x.p, -x.e, -x.f⟩
  mul x y :=
    ⟨x.q * y.q + c * x.e * y.f,
     x.p * y.p + c * x.f * y.e,
     x.q * y.e + x.e * y.p,
     x.p * y.f + x.f * y.q⟩
  smul r x := ⟨r * x.q, r * x.p, r * x.e, r * x.f⟩
  add_assoc := fun x y z => by cases x; cases y; cases z; congr 1 <;> ring
  zero_add := fun x => by cases x; congr 1 <;> ring
  add_zero := fun x => by cases x; congr 1 <;> ring
  neg_add_cancel := fun x => by cases x; congr 1 <;> ring
  add_comm := fun x y => by cases x; cases y; congr 1 <;> ring
  mul_assoc := fun x y z => by cases x; cases y; cases z; congr 1 <;> ring
  one_mul := fun x => by cases x; congr 1 <;> ring
  mul_one := fun x => by cases x; congr 1 <;> ring
  left_distrib := fun x y z => by cases x; cases y; cases z; congr 1 <;> ring
  right_distrib := fun x y z => by cases x; cases y; cases z; congr 1 <;> ring
  smul_add := fun r x y => by cases x; cases y; congr 1 <;> ring
  add_smul := fun r s x => by cases x; congr 1 <;> ring
  mul_smul := fun r s x => by cases x; congr 1 <;> ring
  one_smul := fun x => by cases x; congr 1 <;> ring
  smul_mul_left := fun r x y => by cases x; cases y; congr 1 <;> ring
  smul_mul_right := fun r x y => by cases x; cases y; congr 1 <;> ring

def w4AntiInv (k : Type) [Field k] (c : k) : AlgAntiInv (w4Alg k c) where
  fn x := ⟨x.q, x.p, x.f, x.e⟩
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun x y => by dsimp only [w4Alg]; congr 1 <;> ring
  map_smul := fun _ _ => rfl
  invol := fun _ => rfl

def w4VermaHC (k : Type) [Field k] (c : k) : VermaHCData (w4Alg k c) (w4AntiInv k c) where
  ideal x := x.q = 0 ∧ x.f = 0
  ideal_zero := ⟨rfl, rfl⟩
  ideal_add := fun hu hv => ⟨by simp [w4Alg, hu.1, hv.1], by simp [w4Alg, hu.2, hv.2]⟩
  ideal_smul := fun r {u} hu => ⟨by simp [w4Alg, hu.1], by simp [w4Alg, hu.2]⟩
  ideal_mul_left := fun a {u} hu => ⟨by simp [w4Alg, hu.1, hu.2], by simp [w4Alg, hu.1, hu.2]⟩
  hc x := x.q
  hc_one := rfl
  hc_add := fun _ _ => rfl
  hc_smul := fun _ _ => rfl
  hc_anti := fun _ => rfl
  hc_ideal := fun hu => hu.1
  decomp w := by
    rcases w with ⟨wq, wp, we, wf⟩
    refine ⟨⟨0, 0, wf, 0⟩, ⟨0, wp - wq, we, 0⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    dsimp only [w4Alg, w4AntiInv]
    congr 1 <;> ring

lemma part4b :
    ∀ (k : Type) [Field k] (c : k),
      ∃ (W : AssocAlg k) (ς : AlgAntiInv W) (D : VermaHCData W ς)
        (act : W.carrier → VermaMod D → VermaMod D)
        (mAdd : VermaMod D → VermaMod D → VermaMod D)
        (mSmul : k → VermaMod D → VermaMod D)
        (B : ContravariantForm D act mAdd mSmul)
        (f a b : W.carrier),
        W.mul a b ≠ W.mul b a ∧
        (∀ u v, act u (Quot.mk (vermaRel D) v) = Quot.mk (vermaRel D) (W.mul u v)) ∧
        B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 ∧
        B.pair (act f (Quot.mk (vermaRel D) W.one))
               (act f (Quot.mk (vermaRel D) W.one)) = c ∧
        (c = 1 → ∀ x, (∀ y, B.pair x y = 0) → x = Quot.mk (vermaRel D) W.zero) ∧
        (c = 0 → act f (Quot.mk (vermaRel D) W.one) ≠ Quot.mk (vermaRel D) W.zero ∧
          ∀ y, B.pair (act f (Quot.mk (vermaRel D) W.one)) y = 0) := by
  intro k _ c
  let W := w4Alg k c
  let ς := w4AntiInv k c
  let D := w4VermaHC k c
  let act := vermaAct D
  let mAdd := vermaAdd D
  let mSmul := vermaSmul D
  let B := mkShapovalovForm D
  let f : W.carrier := ⟨0, 0, 0, 1⟩
  let a : W.carrier := ⟨1, 0, 0, 0⟩
  let b : W.carrier := ⟨0, 0, 1, 0⟩
  refine ⟨W, ς, D, act, mAdd, mSmul, B, f, a, b, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have he : (W.mul a b).e = (W.mul b a).e := congrArg W4.e h
    dsimp only [W, w4Alg, a, b] at he
    have h10 : (1 : k) = 0 := by simpa using he
    exact one_ne_zero h10
  · change (mkShapovalovForm D).pair (Quot.mk (vermaRel D) W.one)
        (Quot.mk (vermaRel D) W.one) = 1
    rw [mkShapovalovForm_pair]
    dsimp only [W, w4Alg, ς, w4AntiInv, D, w4VermaHC]
    ring
  · change (mkShapovalovForm D).pair (vermaAct D f (Quot.mk (vermaRel D) W.one))
        (vermaAct D f (Quot.mk (vermaRel D) W.one)) = c
    rw [vermaAct_mk, mkShapovalovForm_pair]
    dsimp only [W, w4Alg, ς, w4AntiInv, D, w4VermaHC, f]
    ring
  · intro hc1 x hrad
    have hmain : ∀ z, (∀ y, B.pair z y = 0) → z = Quot.mk (vermaRel D) W.zero :=
      Quot.ind fun u hradu => by
        have hq : u.q = 0 := by
          have h1 := hradu (Quot.mk (vermaRel D) W.one)
          change (mkShapovalovForm D).pair (Quot.mk (vermaRel D) u)
            (Quot.mk (vermaRel D) W.one) = 0 at h1
          rw [mkShapovalovForm_pair] at h1
          dsimp only [W, w4Alg, ς, w4AntiInv, D, w4VermaHC] at h1
          rw [hc1] at h1
          simpa using h1
        have hf : u.f = 0 := by
          have h2 := hradu (Quot.mk (vermaRel D) f)
          change (mkShapovalovForm D).pair (Quot.mk (vermaRel D) u)
            (Quot.mk (vermaRel D) f) = 0 at h2
          rw [mkShapovalovForm_pair] at h2
          dsimp only [W, w4Alg, ς, w4AntiInv, D, w4VermaHC, f] at h2
          rw [hc1] at h2
          simpa using h2
        exact Quot.sound ⟨by simp [W, w4Alg, hq], by simp [W, w4Alg, hf]⟩
    exact hmain x hrad
  · intro hc0
    refine ⟨?_, ?_⟩
    · intro hEq
      let toVec : VermaMod D → k × k := Quot.lift (fun u => (u.q, u.f)) (fun u v huv => by
        dsimp only [vermaRel, D, w4VermaHC, W, w4Alg] at huv
        ext
        · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using huv.1)
        · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using huv.2))
      have hV := congrArg toVec hEq
      dsimp only [toVec, act, vermaAct, W, w4Alg, f] at hV
      have h10 : (1 : k) = 0 := by simpa using congrArg Prod.snd hV
      exact one_ne_zero h10
    · have hmain : ∀ y, B.pair (act f (Quot.mk (vermaRel D) W.one)) y = 0 :=
        Quot.ind fun v => by
          change (mkShapovalovForm D).pair (vermaAct D f (Quot.mk (vermaRel D) W.one))
            (Quot.mk (vermaRel D) v) = 0
          rw [vermaAct_mk, mkShapovalovForm_pair]
          dsimp only [W, w4Alg, ς, w4AntiInv, D, w4VermaHC, f]
          rw [hc0]
          ring
      exact hmain

end Part4b

end OMA.P_mo_14612

theorem OMA.solution : type_of% @OMA.S_mo_14612.main :=
  ⟨OMA.P_mo_14612.part1,
   OMA.P_mo_14612.part2a,
   OMA.P_mo_14612.part2b,
   OMA.P_mo_14612.part3,
   OMA.P_mo_14612.part4a,
   OMA.P_mo_14612.part4b⟩
