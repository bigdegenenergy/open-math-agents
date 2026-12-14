import OMAStatements.S_mo_143511
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_143511

namespace OMA.P_mo_143511

section ProdHelpers

variable {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]

@[simp] lemma prodAdd_mk (a0 b0 : A0) (a1 b1 : A1) :
    prodAdd (a0, a1) (b0, b1) = (a0 + b0, a1 + b1) := rfl

@[simp] lemma prodNeg_mk (a0 : A0) (a1 : A1) :
    prodNeg (a0, a1) = (-a0, -a1) := rfl

@[simp] lemma prodSub_mk (a0 b0 : A0) (a1 b1 : A1) :
    prodSub (a0, a1) (b0, b1) = (a0 - b0, a1 - b1) := rfl

lemma prodAdd_assoc (x y z : A0 × A1) :
    prodAdd (prodAdd x y) z = prodAdd x (prodAdd y z) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
  simp [add_assoc]

lemma prodAdd_comm (x y : A0 × A1) :
    prodAdd x y = prodAdd y x := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp [add_comm]

@[simp] lemma prodAdd_zero (x : A0 × A1) :
    prodAdd x ((0 : A0), (0 : A1)) = x := by
  rcases x with ⟨x0, x1⟩; simp

@[simp] lemma zero_prodAdd (x : A0 × A1) :
    prodAdd ((0 : A0), (0 : A1)) x = x := by
  rcases x with ⟨x0, x1⟩; simp

@[simp] lemma prodNeg_zero :
    prodNeg ((0 : A0), (0 : A1)) = ((0 : A0), (0 : A1)) := by
  simp

@[simp] lemma prodNeg_neg (x : A0 × A1) :
    prodNeg (prodNeg x) = x := by
  rcases x with ⟨x0, x1⟩; simp

lemma prodNeg_prodAdd (x y : A0 × A1) :
    prodNeg (prodAdd x y) = prodAdd (prodNeg x) (prodNeg y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp [neg_add, add_comm]

lemma prodSub_eq (x y : A0 × A1) :
    prodSub x y = prodAdd x (prodNeg y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp [sub_eq_add_neg]

@[simp] lemma prodSub_zero (x : A0 × A1) :
    prodSub x ((0 : A0), (0 : A1)) = x := by
  rcases x with ⟨x0, x1⟩; simp

@[simp] lemma zero_prodSub (x : A0 × A1) :
    prodSub ((0 : A0), (0 : A1)) x = prodNeg x := by
  rcases x with ⟨x0, x1⟩; simp

@[simp] lemma prodSgn_false (x : A0 × A1) : prodSgn false x = x := rfl

@[simp] lemma prodSgn_true (x : A0 × A1) : prodSgn true x = prodNeg x := rfl

@[simp] lemma prodSgn_zero (b : Bool) :
    prodSgn b ((0 : A0), (0 : A1)) = ((0 : A0), (0 : A1)) := by
  cases b <;> simp

lemma prodSgn_prodSgn (a b : Bool) (x : A0 × A1) :
    prodSgn a (prodSgn b x) = prodSgn (a ^^ b) x := by
  cases a <;> cases b <;> simp

lemma prodSgn_not (b : Bool) (x : A0 × A1) :
    prodSgn (!b) x = prodNeg (prodSgn b x) := by
  cases b <;> simp

lemma prodSgn_prodAdd (b : Bool) (x y : A0 × A1) :
    prodSgn b (prodAdd x y) = prodAdd (prodSgn b x) (prodSgn b y) := by
  cases b <;> simp [prodNeg_prodAdd]

lemma prodSgn_prodNeg (b : Bool) (x : A0 × A1) :
    prodSgn b (prodNeg x) = prodNeg (prodSgn b x) := by
  cases b <;> simp

lemma prodSgn_prodSub (b : Bool) (x y : A0 × A1) :
    prodSgn b (prodSub x y) = prodSub (prodSgn b x) (prodSgn b y) := by
  rw [prodSub_eq, prodSgn_prodAdd, prodSgn_prodNeg, ← prodSub_eq]

lemma prodAdd_prodSgn_not (b : Bool) (x : A0 × A1) :
    prodAdd (prodSgn b x) (prodSgn (!b) x) = ((0 : A0), (0 : A1)) := by
  rcases x with ⟨x0, x1⟩
  cases b <;> simp

lemma prodAdd_opp_sgn {a b : Bool} (h : a = !b) (x : A0 × A1) :
    prodAdd (prodSgn a x) (prodSgn b x) = ((0 : A0), (0 : A1)) := by
  subst h; rw [prodAdd_comm]; exact prodAdd_prodSgn_not b x

lemma prodAdd_sub_cancel (a b c d e : A0 × A1)
    (h1 : prodAdd (prodSub a c) d = (0, 0))
    (h2 : prodAdd b e = (0, 0)) :
    prodAdd (prodSub a (prodAdd b c)) (prodSub d e) = (0, 0) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
  rcases d with ⟨d0, d1⟩; rcases e with ⟨e0, e1⟩
  simp only [prodAdd_mk, prodSub_mk, Prod.mk.injEq] at h1 h2 ⊢
  constructor
  · calc a0 - (b0 + c0) + (d0 - e0) = (a0 - c0 + d0) - (b0 + e0) := by abel
      _ = 0 - 0 := by rw [h1.1, h2.1]
      _ = 0 := sub_zero 0
  · calc a1 - (b1 + c1) + (d1 - e1) = (a1 - c1 + d1) - (b1 + e1) := by abel
      _ = 0 - 0 := by rw [h1.2, h2.2]
      _ = 0 := sub_zero 0

lemma prodAdd_7_cancel (a b c d e f g : A0 × A1)
    (h1 : prodAdd a (prodNeg f) = (0, 0))
    (h2 : prodAdd b c = (0, 0))
    (h3 : prodAdd d (prodAdd (prodNeg e) (prodNeg g)) = (0, 0)) :
    prodSub (prodAdd (prodAdd a b) (prodSub (prodAdd c d) e)) (prodAdd f g) = (0, 0) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
  rcases d with ⟨d0, d1⟩; rcases e with ⟨e0, e1⟩; rcases f with ⟨f0, f1⟩; rcases g with ⟨g0, g1⟩
  simp only [prodAdd_mk, prodSub_mk, prodNeg_mk, Prod.mk.injEq] at h1 h2 h3 ⊢
  constructor
  · calc ((a0 + b0) + (c0 + d0 - e0)) - (f0 + g0)
        = (a0 + -f0) + (b0 + c0) + (d0 + (-e0 + -g0)) := by abel
      _ = 0 + 0 + 0 := by rw [h1.1, h2.1, h3.1]
      _ = 0 := by abel
  · calc ((a1 + b1) + (c1 + d1 - e1)) - (f1 + g1)
        = (a1 + -f1) + (b1 + c1) + (d1 + (-e1 + -g1)) := by abel
      _ = 0 + 0 + 0 := by rw [h1.2, h2.2, h3.2]
      _ = 0 := by abel

end ProdHelpers

section DGAHelpers

variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable (A : AugSuperDGA R A0 A1)

lemma d0_zero : A.d0 0 = 0 := by
  have hs := A.d0_add 0 0
  rw [add_zero] at hs
  have h2 := congrArg (fun t => -(A.d0 0) + t) hs
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

lemma d0_neg (x : A0) : A.d0 (-x) = -(A.d0 x) := by
  have h := A.d0_add x (-x)
  rw [add_neg_cancel, d0_zero A] at h
  have h2 := congrArg (fun t => -(A.d0 x) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

lemma d1_zero : A.d1 0 = 0 := by
  have hs := A.d1_add 0 0
  rw [add_zero] at hs
  have h2 := congrArg (fun t => -(A.d1 0) + t) hs
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

lemma d1_neg (y : A1) : A.d1 (-y) = -(A.d1 y) := by
  have h := A.d1_add y (-y)
  rw [add_neg_cancel, d1_zero A] at h
  have h2 := congrArg (fun t => -(A.d1 y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

lemma smul0_zero_right (r : R) : A.smul0 r 0 = 0 := by
  have h := A.smul0_add r 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => -(A.smul0 r 0) + t) h
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

lemma smul1_zero_right (r : R) : A.smul1 r 0 = 0 := by
  have h := A.smul1_add r 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => -(A.smul1 r 0) + t) h
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

lemma smul0_neg (r : R) (x : A0) : A.smul0 r (-x) = -(A.smul0 r x) := by
  have h := A.smul0_add r x (-x)
  rw [add_neg_cancel, smul0_zero_right A] at h
  have h2 := congrArg (fun t => -(A.smul0 r x) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

lemma smul1_neg (r : R) (y : A1) : A.smul1 r (-y) = -(A.smul1 r y) := by
  have h := A.smul1_add r y (-y)
  rw [add_neg_cancel, smul1_zero_right A] at h
  have h2 := congrArg (fun t => -(A.smul1 r y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

lemma mul00_add_right (x y z : A0) : A.mul00 x (y + z) = A.mul00 x y + A.mul00 x z := by
  rw [A.mul00_comm, A.mul00_add_left, A.mul00_comm y x, A.mul00_comm z x]

lemma mul11_add_right (x y z : A1) : A.mul11 x (y + z) = A.mul11 x y + A.mul11 x z := by
  rw [A.mul11_anticomm, A.mul11_add_left, A.mul11_anticomm y x, A.mul11_anticomm z x, neg_add]
  abel

lemma mul00_zero_left (x : A0) : A.mul00 0 x = 0 := by
  have h := A.mul00_smul_left 0 0 x
  rw [A.smul0_zero, A.smul0_zero] at h; exact h

lemma mul00_zero_right (x : A0) : A.mul00 x 0 = 0 := by
  rw [A.mul00_comm, mul00_zero_left]

lemma mul01_zero_left (y : A1) : A.mul01 0 y = 0 := by
  have h := A.mul01_smul_left 0 0 y
  rw [A.smul0_zero, A.smul1_zero] at h; exact h

lemma mul01_zero_right (x : A0) : A.mul01 x 0 = 0 := by
  have h := A.mul01_smul_right 0 x 0
  rw [A.smul1_zero, A.smul1_zero] at h; exact h

lemma mul11_zero_left (y : A1) : A.mul11 0 y = 0 := by
  have h := A.mul11_smul_left 0 0 y
  rw [A.smul1_zero, A.smul0_zero] at h; exact h

lemma mul11_zero_right (x : A1) : A.mul11 x 0 = 0 := by
  rw [A.mul11_anticomm, mul11_zero_left, neg_zero]

lemma mul00_neg_left (x y : A0) : A.mul00 (-x) y = -(A.mul00 x y) := by
  have h := A.mul00_add_left x (-x) y
  rw [add_neg_cancel, mul00_zero_left] at h
  have h2 := congrArg (fun t => -(A.mul00 x y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

lemma mul00_neg_right (x y : A0) : A.mul00 x (-y) = -(A.mul00 x y) := by
  rw [A.mul00_comm, mul00_neg_left, A.mul00_comm]

lemma mul01_neg_left (x : A0) (y : A1) : A.mul01 (-x) y = -(A.mul01 x y) := by
  have h := A.mul01_add_left x (-x) y
  rw [add_neg_cancel, mul01_zero_left] at h
  have h2 := congrArg (fun t => -(A.mul01 x y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

lemma mul01_neg_right (x : A0) (y : A1) : A.mul01 x (-y) = -(A.mul01 x y) := by
  have h := A.mul01_add_right x y (-y)
  rw [add_neg_cancel, mul01_zero_right] at h
  have h2 := congrArg (fun t => -(A.mul01 x y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

lemma mul11_neg_left (x y : A1) : A.mul11 (-x) y = -(A.mul11 x y) := by
  have h := A.mul11_add_left x (-x) y
  rw [add_neg_cancel, mul11_zero_left] at h
  have h2 := congrArg (fun t => -(A.mul11 x y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

lemma mul11_neg_right (x y : A1) : A.mul11 x (-y) = -(A.mul11 x y) := by
  rw [A.mul11_anticomm, mul11_neg_left, A.mul11_anticomm, neg_neg]

lemma eps_zero : A.eps 0 = 0 := by
  have h := A.eps_smul 0 0
  rw [A.smul0_zero, zero_mul] at h; exact h

lemma eps_neg (x : A0) : A.eps (-x) = -(A.eps x) := by
  have h := A.eps_add x (-x)
  rw [add_neg_cancel, eps_zero] at h
  have h2 := congrArg (fun t => -(A.eps x) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

lemma prodSmul_zero_left (x : A0 × A1) : prodSmul A 0 x = (0, 0) := by
  rcases x with ⟨x0, x1⟩
  simp [prodSmul, A.smul0_zero, A.smul1_zero]

lemma prodSmul_zero_right (r : R) : prodSmul A r (0, 0) = (0, 0) := by
  simp [prodSmul, smul0_zero_right, smul1_zero_right]

lemma prodSmul_add (r : R) (x y : A0 × A1) :
    prodSmul A r (prodAdd x y) = prodAdd (prodSmul A r x) (prodSmul A r y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp [prodSmul, A.smul0_add, A.smul1_add]

lemma prodSmul_neg (r : R) (x : A0 × A1) :
    prodSmul A r (prodNeg x) = prodNeg (prodSmul A r x) := by
  rcases x with ⟨x0, x1⟩
  simp [prodSmul, smul0_neg, smul1_neg]

lemma prodSmul_sub (r : R) (x y : A0 × A1) :
    prodSmul A r (prodSub x y) = prodSub (prodSmul A r x) (prodSmul A r y) := by
  rw [prodSub_eq, prodSmul_add, prodSmul_neg, ← prodSub_eq]

lemma prodSmul_sgn (r : R) (b : Bool) (x : A0 × A1) :
    prodSmul A r (prodSgn b x) = prodSgn b (prodSmul A r x) := by
  cases b <;> simp [prodSmul_neg]

lemma prodSmul_mul (r s : R) (x : A0 × A1) :
    prodSmul A (r * s) x = prodSmul A r (prodSmul A s x) := by
  rcases x with ⟨x0, x1⟩
  simp [prodSmul, A.smul0_mul, A.smul1_mul]

lemma prodSmul_one (x : A0 × A1) : prodSmul A 1 x = x := by
  rcases x with ⟨x0, x1⟩
  simp [prodSmul, A.smul0_one, A.smul1_one]

lemma dsProd_add (x y : A0 × A1) :
    dsProd A (prodAdd x y) = prodAdd (dsProd A x) (dsProd A y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp [dsProd, A.d0_add, A.d1_add, neg_add]; constructor <;> abel

lemma dsProd_neg (x : A0 × A1) :
    dsProd A (prodNeg x) = prodNeg (dsProd A x) := by
  rcases x with ⟨x0, x1⟩
  simp [dsProd, d0_neg, d1_neg]

lemma dsProd_sub (x y : A0 × A1) :
    dsProd A (prodSub x y) = prodSub (dsProd A x) (dsProd A y) := by
  rw [prodSub_eq, dsProd_add, dsProd_neg, ← prodSub_eq]

lemma dsProd_sgn (b : Bool) (x : A0 × A1) :
    dsProd A (prodSgn b x) = prodSgn b (dsProd A x) := by
  cases b <;> simp [dsProd_neg]

lemma dsProd_smul (r : R) (x : A0 × A1) :
    dsProd A (prodSmul A r x) = prodSmul A r (dsProd A x) := by
  rcases x with ⟨x0, x1⟩
  simp [dsProd, prodSmul, A.d0_smul, A.d1_smul, smul0_neg, smul1_neg]

lemma dsProd_dsProd (x : A0 × A1) :
    dsProd A (dsProd A x) = (0, 0) := by
  rcases x with ⟨x0, x1⟩
  simp [dsProd, d0_neg, d1_neg, A.d0_d1, A.d1_d0]

lemma mProd_zero_left (y : A0 × A1) : mProd A (0, 0) y = (0, 0) := by
  rcases y with ⟨y0, y1⟩
  simp [mProd, mul00_zero_left, mul11_zero_left, mul01_zero_left, mul01_zero_right]

lemma mProd_zero_right (x : A0 × A1) : mProd A x (0, 0) = (0, 0) := by
  rcases x with ⟨x0, x1⟩
  simp [mProd, mul00_zero_right, mul11_zero_right, mul01_zero_left, mul01_zero_right]

lemma mProd_add_left (x1 x2 y : A0 × A1) :
    mProd A (prodAdd x1 x2) y = prodAdd (mProd A x1 y) (mProd A x2 y) := by
  rcases x1 with ⟨a0, a1⟩; rcases x2 with ⟨b0, b1⟩; rcases y with ⟨y0, y1⟩
  simp only [prodAdd_mk, mProd, A.mul00_add_left, A.mul11_add_left, A.mul01_add_left,
    A.mul01_add_right, Prod.mk.injEq]
  constructor <;> abel

lemma mProd_add_right (x y1 y2 : A0 × A1) :
    mProd A x (prodAdd y1 y2) = prodAdd (mProd A x y1) (mProd A x y2) := by
  rcases x with ⟨x0, x1⟩; rcases y1 with ⟨a0, a1⟩; rcases y2 with ⟨b0, b1⟩
  simp only [prodAdd_mk, mProd, mul00_add_right, mul11_add_right, A.mul01_add_left,
    A.mul01_add_right, Prod.mk.injEq]
  constructor <;> abel

lemma mProd_neg_left (x y : A0 × A1) :
    mProd A (prodNeg x) y = prodNeg (mProd A x y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp only [prodNeg_mk, mProd, mul00_neg_left, mul11_neg_left, mul01_neg_left,
    mul01_neg_right, Prod.mk.injEq]
  constructor <;> abel

lemma mProd_neg_right (x y : A0 × A1) :
    mProd A x (prodNeg y) = prodNeg (mProd A x y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp only [prodNeg_mk, mProd, mul00_neg_right, mul11_neg_right, mul01_neg_left,
    mul01_neg_right, Prod.mk.injEq]
  constructor <;> abel

lemma mProd_sub_left (x1 x2 y : A0 × A1) :
    mProd A (prodSub x1 x2) y = prodSub (mProd A x1 y) (mProd A x2 y) := by
  rw [prodSub_eq, mProd_add_left, mProd_neg_left, ← prodSub_eq]

lemma mProd_sub_right (x y1 y2 : A0 × A1) :
    mProd A x (prodSub y1 y2) = prodSub (mProd A x y1) (mProd A x y2) := by
  rw [prodSub_eq, mProd_add_right, mProd_neg_right, ← prodSub_eq]

lemma mProd_sgn_left (b : Bool) (x y : A0 × A1) :
    mProd A (prodSgn b x) y = prodSgn b (mProd A x y) := by
  cases b <;> simp [mProd_neg_left]

lemma mProd_sgn_right (b : Bool) (x y : A0 × A1) :
    mProd A x (prodSgn b y) = prodSgn b (mProd A x y) := by
  cases b <;> simp [mProd_neg_right]

lemma mProd_smul_left (r : R) (x y : A0 × A1) :
    mProd A (prodSmul A r x) y = prodSmul A r (mProd A x y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp only [prodSmul, mProd, A.mul00_smul_left, A.mul11_smul_left, A.mul01_smul_left,
    A.mul01_smul_right, Prod.mk.injEq]
  constructor
  · rw [sub_eq_add_neg, sub_eq_add_neg, A.smul0_add, smul0_neg]
  · rw [sub_eq_add_neg, sub_eq_add_neg, A.smul1_add, smul1_neg]

lemma mProd_smul_right (r : R) (x y : A0 × A1) :
    mProd A x (prodSmul A r y) = prodSmul A r (mProd A x y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  simp only [prodSmul, mProd, Prod.mk.injEq]
  constructor
  · have h1 : A.mul00 x0 (A.smul0 r y0) = A.smul0 r (A.mul00 x0 y0) := by
      rw [A.mul00_comm, A.mul00_smul_left, A.mul00_comm]
    have h2 : A.mul11 x1 (A.smul1 r y1) = A.smul0 r (A.mul11 x1 y1) := by
      rw [A.mul11_anticomm, A.mul11_smul_left, A.mul11_anticomm, smul0_neg, neg_neg]
    rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, A.smul0_add, smul0_neg]
  · rw [A.mul01_smul_right, A.mul01_smul_left, sub_eq_add_neg, sub_eq_add_neg,
      A.smul1_add, smul1_neg]

def IsHomog (p : Bool) (x : A0 × A1) : Prop :=
  if p then x.2 = 0 else x.1 = 0

lemma isHomog_zero (p : Bool) : IsHomog p ((0 : A0), (0 : A1)) := by
  cases p <;> rfl

lemma isHomog_add {p : Bool} {x y : A0 × A1} (hx : IsHomog p x) (hy : IsHomog p y) :
    IsHomog p (prodAdd x y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  cases p <;> simp [IsHomog] at hx hy ⊢ <;> rw [hx, hy, add_zero]

lemma isHomog_neg {p : Bool} {x : A0 × A1} (hx : IsHomog p x) :
    IsHomog p (prodNeg x) := by
  rcases x with ⟨x0, x1⟩
  cases p <;> simp [IsHomog, prodNeg] at hx ⊢ <;> simp [hx]

lemma isHomog_sub {p : Bool} {x y : A0 × A1} (hx : IsHomog p x) (hy : IsHomog p y) :
    IsHomog p (prodSub x y) := by
  rw [prodSub_eq]; exact isHomog_add hx (isHomog_neg hy)

lemma isHomog_sgn {p : Bool} (b : Bool) {x : A0 × A1} (hx : IsHomog p x) :
    IsHomog p (prodSgn b x) := by
  cases b
  · exact hx
  · exact isHomog_neg hx

lemma isHomog_smul {p : Bool} (r : R) {x : A0 × A1} (hx : IsHomog p x) :
    IsHomog p (prodSmul A r x) := by
  rcases x with ⟨x0, x1⟩
  cases p <;> simp [IsHomog, prodSmul] at hx ⊢ <;> rw [hx] <;> simp [smul0_zero_right, smul1_zero_right]

lemma isHomog_dsProd {p : Bool} {x : A0 × A1} (hx : IsHomog p x) :
    IsHomog (!p) (dsProd A x) := by
  rcases x with ⟨x0, x1⟩
  cases p
  · simp [IsHomog, dsProd] at hx ⊢; simp [hx, d0_zero]
  · simp [IsHomog, dsProd] at hx ⊢; simp [hx, d1_zero]

lemma isHomog_mProd {px py : Bool} {x y : A0 × A1} (hx : IsHomog px x) (hy : IsHomog py y) :
    IsHomog (!(px ^^ py)) (mProd A x y) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  cases px <;> cases py <;> simp [IsHomog, mProd] at hx hy ⊢
  · rw [hx, hy, mul01_zero_left, mul01_zero_left, sub_self]
  · rw [hx, hy, mul00_zero_left, mul11_zero_right, sub_self]
  · rw [hx, hy, mul00_zero_right, mul11_zero_left, sub_self]
  · rw [hx, hy, mul01_zero_right, mul01_zero_right, sub_self]

lemma mProd_assoc_homog {px : Bool} {x : A0 × A1} (hx : IsHomog px x) (y z : A0 × A1) :
    mProd A (mProd A x y) z = prodSgn (!px) (mProd A x (mProd A y z)) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
  cases px
  · simp [IsHomog] at hx
    subst hx
    simp only [Bool.not_false, prodSgn_true, mProd, mul00_zero_left, mul01_zero_right,
      zero_sub, prodNeg_mk, mul00_neg_left, mul11_neg_left, mul01_neg_left,
      mul01_neg_right, Prod.mk.injEq]
    constructor
    · rw [mul01_zero_left, zero_sub, mul11_neg_left]
      simp only [sub_eq_add_neg, mul11_add_right, mul11_neg_right]
      have h1 : A.mul11 x1 (A.mul01 y0 z1) = A.mul11 (A.mul01 y0 x1) z1 := by
        rw [A.mul11_anticomm x1 _, A.mul011_assoc, A.mul11_anticomm z1 x1,
          mul00_neg_right, neg_neg, A.mul011_assoc]
      have h2 : A.mul11 x1 (A.mul01 z0 y1) = A.mul00 (A.mul11 x1 y1) z0 := by
        rw [A.mul11_anticomm x1 _, A.mul011_assoc, A.mul11_anticomm y1 x1,
          mul00_neg_right, A.mul00_comm z0 _, neg_neg]
      rw [h1, h2]; abel
    · simp only [mul01_zero_left, sub_eq_add_neg, zero_add, A.mul01_add_left,
        mul01_neg_left, mul01_neg_right, neg_zero, add_zero]
      rw [A.mul111_assoc]
      have h1 : A.mul01 (A.mul00 y0 z0) x1 = A.mul01 z0 (A.mul01 y0 x1) := by
        rw [A.mul00_comm y0 z0, A.mul001_assoc]
      rw [h1]; abel
  · simp [IsHomog] at hx
    subst hx
    simp only [Bool.not_true, prodSgn_false, mProd, mul11_zero_left, mul01_zero_right,
      sub_zero, Prod.mk.injEq]
    constructor
    · rw [A.mul00_assoc, A.mul011_assoc]
      simp only [sub_eq_add_neg, mul00_add_right, mul00_neg_right]
    · rw [A.mul001_assoc]
      have h1 : A.mul01 z0 (A.mul01 x0 y1) = A.mul01 x0 (A.mul01 z0 y1) := by
        rw [← A.mul001_assoc, A.mul00_comm z0 x0, A.mul001_assoc]
      rw [h1]
      simp only [sub_eq_add_neg, A.mul01_add_right, mul01_neg_right]

lemma dsProd_mProd_homog {px : Bool} {x : A0 × A1} (hx : IsHomog px x) (y : A0 × A1) :
    dsProd A (mProd A x y) =
      prodAdd (prodNeg (mProd A (dsProd A x) y))
              (prodSgn (!px) (mProd A x (dsProd A y))) := by
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  cases px
  · simp [IsHomog] at hx
    subst hx
    simp only [Bool.not_false, prodSgn_true, mProd, dsProd, mul00_zero_left, mul01_zero_right,
      zero_sub, d1_neg, d0_neg, neg_neg, d0_zero, neg_zero, mul11_zero_left,
      mul01_zero_left, sub_zero, prodNeg_mk, prodAdd_mk, Prod.mk.injEq]
    rw [A.d1_mul01, A.d0_mul11]
    constructor
    · rw [mul00_neg_left, mul11_neg_right, A.mul11_anticomm x1 (A.d0 y0), A.mul00_comm (A.d1 x1) y0]
      abel
    · rw [mul01_neg_left, mul01_neg_left]
      abel
  · simp [IsHomog] at hx
    subst hx
    simp only [Bool.not_true, prodSgn_false, mProd, dsProd, mul11_zero_left, mul01_zero_right,
      mul01_zero_left, sub_zero, d1_zero, neg_zero, mul00_zero_left, zero_sub,
      prodNeg_mk, prodAdd_mk, Prod.mk.injEq]
    rw [A.d1_mul01, A.d0_mul00]
    constructor
    · rw [mul00_neg_right, mul11_neg_left, neg_add]; abel
    · rw [mul01_neg_right, mul01_neg_right, neg_add]; abel

lemma abarPar_dsBar (u : Abar A) : abarPar (dsBar u) = !(abarPar u) := by
  cases u <;> rfl

lemma sPar_dsBar (u : Abar A) : sPar (dsBar u) = !(sPar u) := by
  cases u <;> rfl

lemma abarPar_mBar (u v : Abar A) : abarPar (mBar u v) = (abarPar u ^^ abarPar v) := by
  cases u <;> cases v <;> rfl

lemma sPar_mBar (u v : Abar A) : sPar (mBar u v) = !(sPar u ^^ sPar v) := by
  cases u <;> cases v <;> rfl

lemma abarPar_abarSmul (r : R) (u : Abar A) : abarPar (abarSmul r u) = abarPar u := by
  cases u <;> rfl

lemma sPar_abarSmul (r : R) (u : Abar A) : sPar (abarSmul r u) = sPar u := by
  cases u <;> rfl

lemma abarPar_abarAdd (u v : Abar A) (h : abarPar u = abarPar v) :
    abarPar (abarAdd u v h) = abarPar u := by
  cases u <;> cases v <;> cases h <;> rfl

lemma sPar_abarAdd (u v : Abar A) (h : abarPar u = abarPar v) :
    sPar (abarAdd u v h) = sPar u := by
  cases u <;> cases v <;> cases h <;> rfl

lemma isHomog_abarVal (u : Abar A) : IsHomog (sPar u) (abarVal u) := by
  cases u <;> rfl

lemma abarVal_dsBar (u : Abar A) : abarVal (dsBar u) = dsProd A (abarVal u) := by
  cases u with
  | inl x => simp [dsBar, abarVal, dsProd, d1_zero]
  | inr y => simp [dsBar, abarVal, dsProd, d0_zero]

lemma abarVal_mBar (u v : Abar A) : abarVal (mBar u v) = mProd A (abarVal u) (abarVal v) := by
  cases u <;> cases v <;>
    simp [mBar, abarVal, mProd, mul00_zero_left, mul00_zero_right,
      mul11_zero_left, mul11_zero_right, mul01_zero_left, mul01_zero_right]

lemma abarVal_abarAdd (u v : Abar A) (h : abarPar u = abarPar v) :
    abarVal (abarAdd u v h) = prodAdd (abarVal u) (abarVal v) := by
  cases u <;> cases v <;> cases h <;> simp [abarAdd, abarVal]

lemma abarVal_abarSmul (r : R) (u : Abar A) :
    abarVal (abarSmul r u) = prodSmul A r (abarVal u) := by
  cases u <;> simp [abarSmul, abarVal, prodSmul, smul0_zero_right, smul1_zero_right]

lemma dsBar_abarSmul (r : R) (u : Abar A) :
    dsBar (abarSmul r u) = abarSmul r (dsBar u) := by
  cases u with
  | inl x => simp [dsBar, abarSmul, A.d0_smul, smul1_neg]
  | inr y =>
    apply congrArg Sum.inl; apply Subtype.ext
    simp [A.d1_smul, smul0_neg]

lemma mBar_abarSmul_left (r : R) (u v : Abar A) :
    mBar (abarSmul r u) v = abarSmul r (mBar u v) := by
  cases u <;> cases v <;> simp [mBar, abarSmul, A.mul00_smul_left, A.mul01_smul_left,
    A.mul01_smul_right, A.mul11_smul_left, smul0_neg, smul1_neg]

lemma mBar_abarSmul_right (r : R) (u v : Abar A) :
    mBar u (abarSmul r v) = abarSmul r (mBar u v) := by
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      apply congrArg Sum.inl; apply Subtype.ext; dsimp only
      rw [A.mul00_comm, A.mul00_smul_left, A.mul00_comm]
    | inr y => simp [mBar, abarSmul, A.mul01_smul_right]
  | inr x =>
    cases v with
    | inl y => simp [mBar, abarSmul, A.mul01_smul_left, smul1_neg]
    | inr y =>
      apply congrArg Sum.inl; apply Subtype.ext; dsimp only
      rw [A.mul11_anticomm, A.mul11_smul_left, A.mul11_anticomm, smul0_neg, neg_neg]

lemma dsBar_abarAdd (u v : Abar A) (h : abarPar u = abarPar v) :
    dsBar (abarAdd u v h) = abarAdd (dsBar u) (dsBar v) (by simp [abarPar_dsBar, h]) := by
  cases u <;> cases v <;> cases h
  · simp [dsBar, abarAdd, A.d0_add]; abel
  · apply congrArg Sum.inl; apply Subtype.ext
    simp [A.d1_add]; abel

lemma mBar_abarAdd_left (u v w : Abar A) (h : abarPar u = abarPar v) :
    mBar (abarAdd u v h) w = abarAdd (mBar u w) (mBar v w) (by simp [abarPar_mBar, h]) := by
  cases u <;> cases v <;> cases h <;> cases w <;>
    simp [mBar, abarAdd, A.mul00_add_left, A.mul01_add_left, A.mul01_add_right,
      A.mul11_add_left] <;> abel

lemma mBar_abarAdd_right (u v w : Abar A) (h : abarPar v = abarPar w) :
    mBar u (abarAdd v w h) = abarAdd (mBar u v) (mBar u w) (by simp [abarPar_mBar, h]) := by
  cases u <;> cases v <;> cases w <;> cases h <;>
    simp [mBar, abarAdd, mul00_add_right, mul11_add_right, A.mul01_add_left,
      A.mul01_add_right] <;> abel

lemma dsBar_dsBar_eq (u : Abar A) :
    dsBar (dsBar u) = match u with
      | Sum.inl _ => Sum.inl ⟨0, eps_zero A⟩
      | Sum.inr _ => Sum.inr 0 := by
  cases u with
  | inl x =>
    apply congrArg Sum.inl; apply Subtype.ext
    simp [d1_neg, A.d1_d0]
  | inr y =>
    simp [dsBar, d0_neg, A.d0_d1]

lemma listSPar_append (xs ys : List (Abar A)) :
    listSPar (xs ++ ys) = (listSPar xs ^^ listSPar ys) := by
  induction xs with
  | nil => simp [listSPar]
  | cons x xs ih => simp [listSPar, ih]

lemma listSPar_dsBar_slot (pre suf : List (Abar A)) (u : Abar A) :
    listSPar (pre ++ dsBar u :: suf) = !(listSPar (pre ++ u :: suf)) := by
  simp only [listSPar_append, listSPar, sPar_dsBar]
  cases listSPar pre <;> cases sPar u <;> cases listSPar suf <;> rfl

lemma listSPar_mBar_slot (pre suf : List (Abar A)) (u v : Abar A) :
    listSPar (pre ++ mBar u v :: suf) = !(listSPar (pre ++ u :: v :: suf)) := by
  simp only [listSPar_append, listSPar, sPar_mBar]
  cases listSPar pre <;> cases sPar u <;> cases sPar v <;> cases listSPar suf <;> rfl

lemma listSPar_abarAdd_slot (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v) :
    listSPar (pre ++ abarAdd u v h :: suf) = listSPar (pre ++ u :: suf) := by
  simp only [listSPar_append, listSPar, sPar_abarAdd]

lemma listSPar_abarSmul_slot (pre suf : List (Abar A)) (r : R) (u : Abar A) :
    listSPar (pre ++ abarSmul r u :: suf) = listSPar (pre ++ u :: suf) := by
  simp only [listSPar_append, listSPar, sPar_abarSmul]

end DGAHelpers

section CochainHelpers

variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

lemma eval_zero_inl {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (h0 : A.eps 0 = 0) :
    F.eval (pre ++ Sum.inl ⟨0, h0⟩ :: suf) = (0, 0) := by
  have hsub : (Sum.inl ⟨0, h0⟩ : Abar A) = abarSmul 0 (Sum.inl ⟨0, h0⟩) := by
    apply congrArg Sum.inl; apply Subtype.ext; simp [A.smul0_zero]
  rw [hsub, F.eval_smul_slot, prodSmul_zero_left]

lemma eval_zero_inr {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) :
    F.eval (pre ++ Sum.inr 0 :: suf) = (0, 0) := by
  have hsub : (Sum.inr 0 : Abar A) = abarSmul 0 (Sum.inr 0) := by
    simp [abarSmul, A.smul1_zero]
  rw [hsub, F.eval_smul_slot, prodSmul_zero_left]

lemma eval_zero_dsBar_dsBar {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (u : Abar A) :
    F.eval (pre ++ dsBar (dsBar u) :: suf) = (0, 0) := by
  rw [dsBar_dsBar_eq]
  cases u
  · exact eval_zero_inl F pre suf (eps_zero A)
  · exact eval_zero_inr F pre suf

lemma eval_prodSgn_head {q : Bool} (F : HochCochain A q)
    (b : Bool) (u : Abar A) (ws : List (Abar A)) :
    prodSgn b (F.eval (u :: ws)) =
      F.eval ((if b then abarSmul (-1 : R) u else u) :: ws) := by
  cases b
  · rfl
  · simp only [↓reduceIte, prodSgn_true]
    have h := F.eval_smul_slot [] ws (-1 : R) u
    simp only [List.nil_append] at h
    rw [h]
    rcases F.eval (u :: ws) with ⟨b0, b1⟩
    simp only [prodSmul, prodNeg_mk, Prod.mk.injEq]
    constructor
    · have hs := A.smul0_add_left 1 (-1) b0
      rw [add_neg_cancel, A.smul0_zero, A.smul0_one] at hs
      have := congrArg (fun t => -b0 + t) hs.symm
      simpa [← add_assoc, neg_add_cancel] using this.symm
    · have hs := A.smul1_add_left 1 (-1) b1
      rw [add_neg_cancel, A.smul1_zero, A.smul1_one] at hs
      have := congrArg (fun t => -b1 + t) hs.symm
      simpa [← add_assoc, neg_add_cancel] using this.symm

lemma eval_pair_sum_zero {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v)
    (hz : prodAdd (abarVal u) (abarVal v) = (0, 0)) :
    prodAdd (F.eval (pre ++ u :: suf)) (F.eval (pre ++ v :: suf)) = (0, 0) := by
  rw [← F.eval_add_slot pre suf u v h]
  have hzero : abarAdd u v h = match u with
      | Sum.inl _ => Sum.inl ⟨0, eps_zero A⟩
      | Sum.inr _ => Sum.inr 0 := by
    cases u <;> cases v <;> cases h
    · apply congrArg Sum.inl; apply Subtype.ext
      simp [abarVal] at hz ⊢; exact hz
    · simp [abarAdd, abarVal] at hz ⊢; exact hz
  rw [hzero]
  cases u
  · exact eval_zero_inl F pre suf (eps_zero A)
  · exact eval_zero_inr F pre suf

lemma eval_three_sum_zero {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (u v w : Abar A)
    (huv : abarPar u = abarPar v) (huw : abarPar u = abarPar w)
    (hz : prodAdd (prodAdd (abarVal u) (abarVal v)) (abarVal w) = (0, 0)) :
    prodAdd (prodAdd (F.eval (pre ++ u :: suf)) (F.eval (pre ++ v :: suf)))
            (F.eval (pre ++ w :: suf)) = (0, 0) := by
  have huv_par : abarPar (abarAdd u v huv) = abarPar w := by
    rw [abarPar_abarAdd, huw]
  have h1 := F.eval_add_slot pre suf u v huv
  have h2 := F.eval_add_slot pre suf (abarAdd u v huv) w huv_par
  rw [← h1, ← h2]
  have hzero : abarAdd (abarAdd u v huv) w huv_par = match u with
      | Sum.inl _ => Sum.inl ⟨0, eps_zero A⟩
      | Sum.inr _ => Sum.inr 0 := by
    cases u <;> cases v <;> cases w <;> cases huv <;> cases huw
    · apply congrArg Sum.inl; apply Subtype.ext
      simp [abarVal] at hz ⊢; exact hz
    · simp [abarAdd, abarVal] at hz ⊢; exact hz
  rw [hzero]
  cases u
  · exact eval_zero_inl F pre suf (eps_zero A)
  · exact eval_zero_inr F pre suf

def shiftCochain (u : Abar A) {q : Bool} (F : HochCochain A q) :
    HochCochain A (q ^^ sPar u) where
  eval ws := F.eval (u :: ws)
  eval_parity ws := by
    have h := F.eval_parity (u :: ws)
    simp only [listSPar] at h
    rwa [Bool.xor_assoc]
  eval_add_slot pre suf v1 v2 hv := F.eval_add_slot (u :: pre) suf v1 v2 hv
  eval_smul_slot pre suf r v := F.eval_smul_slot (u :: pre) suf r v

lemma isHomog_eval {q : Bool} (F : HochCochain A q) (xs : List (Abar A)) :
    IsHomog (q ^^ listSPar xs) (F.eval xs) :=
  F.eval_parity xs

end CochainHelpers

section Part1Operators

variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

lemma d1Rec_add (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun ys => prodAdd (F ys) (G ys)) xs = prodAdd (d1Rec F xs) (d1Rec G xs) := by
  induction xs generalizing F G with
  | nil => simp [d1Rec]
  | cons u us ih =>
    simp only [d1Rec]
    rw [ih (fun ws => F (u :: ws)) (fun ws => G (u :: ws)), prodSgn_prodAdd]
    rcases F (dsBar u :: us) with ⟨a0, a1⟩
    rcases G (dsBar u :: us) with ⟨b0, b1⟩
    rcases prodSgn (sPar u) (d1Rec (fun ws => F (u :: ws)) us) with ⟨c0, c1⟩
    rcases prodSgn (sPar u) (d1Rec (fun ws => G (u :: ws)) us) with ⟨d0, d1⟩
    simp only [prodAdd_mk, Prod.mk.injEq]
    constructor <;> abel

lemma d1Rec_neg (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun ys => prodNeg (F ys)) xs = prodNeg (d1Rec F xs) := by
  induction xs generalizing F with
  | nil => simp [d1Rec]
  | cons u us ih =>
    simp only [d1Rec]
    rw [ih (fun ws => F (u :: ws)), prodSgn_prodNeg, prodNeg_prodAdd]

lemma d1Rec_sgn (b : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun ys => prodSgn b (F ys)) xs = prodSgn b (d1Rec F xs) := by
  cases b <;> simp [d1Rec_neg]

lemma d1Rec_sub (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun ys => prodSub (F ys) (G ys)) xs = prodSub (d1Rec F xs) (d1Rec G xs) := by
  simp only [prodSub_eq]; rw [d1Rec_add, d1Rec_neg]

lemma d1Rec_dsProd (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun ys => dsProd A (F ys)) xs = dsProd A (d1Rec F xs) := by
  induction xs generalizing F with
  | nil => simp [d1Rec, dsProd, d0_zero, d1_zero]
  | cons u us ih =>
    simp only [d1Rec]
    rw [ih (fun ws => F (u :: ws)), dsProd_add, dsProd_sgn]

lemma d1Rec_mProd_left (c : A0 × A1) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun ys => mProd A c (F ys)) xs = mProd A c (d1Rec F xs) := by
  induction xs generalizing F with
  | nil => simp [d1Rec, mProd_zero_right]
  | cons u us ih =>
    simp only [d1Rec]
    rw [ih (fun ws => F (u :: ws)), mProd_add_right, mProd_sgn_right]

lemma d2Rec_add (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ys => prodAdd (F ys) (G ys)) xs = prodAdd (d2Rec F xs) (d2Rec G xs) := by
  induction xs generalizing F G with
  | nil => simp [d2Rec]
  | cons u us ih =>
    cases us with
    | nil => simp [d2Rec]
    | cons v ws =>
      simp only [d2Rec]
      rw [ih (fun zs => F (u :: zs)) (fun zs => G (u :: zs)), prodSgn_prodAdd]
      rcases F (mBar u v :: ws) with ⟨a0, a1⟩
      rcases G (mBar u v :: ws) with ⟨b0, b1⟩
      rcases prodSgn (sPar u) (d2Rec (fun zs => F (u :: zs)) (v :: ws)) with ⟨c0, c1⟩
      rcases prodSgn (sPar u) (d2Rec (fun zs => G (u :: zs)) (v :: ws)) with ⟨d0, d1⟩
      simp only [prodAdd_mk, Prod.mk.injEq]
      constructor <;> abel

lemma d2Rec_neg (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ys => prodNeg (F ys)) xs = prodNeg (d2Rec F xs) := by
  induction xs generalizing F with
  | nil => simp [d2Rec]
  | cons u us ih =>
    cases us with
    | nil => simp [d2Rec]
    | cons v ws =>
      simp only [d2Rec]
      rw [ih (fun zs => F (u :: zs)), prodSgn_prodNeg, prodNeg_prodAdd]

lemma d2Rec_sgn (b : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ys => prodSgn b (F ys)) xs = prodSgn b (d2Rec F xs) := by
  cases b <;> simp [d2Rec_neg]

lemma d2Rec_sub (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ys => prodSub (F ys) (G ys)) xs = prodSub (d2Rec F xs) (d2Rec G xs) := by
  simp only [prodSub_eq]; rw [d2Rec_add, d2Rec_neg]

lemma d2Rec_dsProd (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ys => dsProd A (F ys)) xs = dsProd A (d2Rec F xs) := by
  induction xs generalizing F with
  | nil => simp [d2Rec, dsProd, d0_zero, d1_zero]
  | cons u us ih =>
    cases us with
    | nil => simp [d2Rec, dsProd, d0_zero, d1_zero]
    | cons v ws =>
      simp only [d2Rec]
      rw [ih (fun zs => F (u :: zs)), dsProd_add, dsProd_sgn]

lemma d2Rec_mProd_left (c : A0 × A1) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ys => mProd A c (F ys)) xs = mProd A c (d2Rec F xs) := by
  induction xs generalizing F with
  | nil => simp [d2Rec, mProd_zero_right]
  | cons u us ih =>
    cases us with
    | nil => simp [d2Rec, mProd_zero_right]
    | cons v ws =>
      simp only [d2Rec]
      rw [ih (fun zs => F (u :: zs)), mProd_add_right, mProd_sgn_right]

lemma rightOuter_add (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ys => prodAdd (F ys) (G ys)) xs =
      prodAdd (rightOuter F xs) (rightOuter G xs) := by
  induction xs generalizing F G with
  | nil => simp [rightOuter]
  | cons u us ih =>
    cases us with
    | nil => simp [rightOuter, mProd_add_left]
    | cons v ws => exact ih (fun zs => F (u :: zs)) (fun zs => G (u :: zs))

lemma rightOuter_neg (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ys => prodNeg (F ys)) xs = prodNeg (rightOuter F xs) := by
  induction xs generalizing F with
  | nil => simp [rightOuter]
  | cons u us ih =>
    cases us with
    | nil => simp [rightOuter, mProd_neg_left]
    | cons v ws => exact ih (fun zs => F (u :: zs))

lemma rightOuter_sgn (b : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ys => prodSgn b (F ys)) xs = prodSgn b (rightOuter F xs) := by
  cases b <;> simp [rightOuter_neg]

lemma rightOuter_sub (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ys => prodSub (F ys) (G ys)) xs =
      prodSub (rightOuter F xs) (rightOuter G xs) := by
  simp only [prodSub_eq]; rw [rightOuter_add, rightOuter_neg]

lemma rightOuter_mProd_left {px : Bool} {x : A0 × A1} (hx : IsHomog px x)
    (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ys => mProd A x (F ys)) xs =
      prodSgn (!px) (mProd A x (rightOuter F xs)) := by
  induction xs generalizing F with
  | nil => simp [rightOuter, mProd_zero_right]
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [rightOuter]
      exact mProd_assoc_homog A hx (F []) (abarVal u)
    | cons v ws =>
      exact ih (fun zs => F (u :: zs))

lemma d1Rec_d1Rec :
    ∀ (xs : List (Abar A)) (q : Bool) (F : HochCochain A q),
      d1Rec (d1Rec F.eval) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro q F; rfl
  | cons u us ih =>
    intro q F
    cases us with
    | nil =>
      simp only [d1Rec, prodSgn_zero, prodAdd_zero]
      exact eval_zero_dsBar_dsBar F [] [] u
    | cons v ws =>
      have h1 : d1Rec (d1Rec F.eval) (u :: v :: ws) =
          prodAdd (d1Rec F.eval (dsBar u :: v :: ws))
            (prodSgn (sPar u) (d1Rec (fun zs => d1Rec F.eval (u :: zs)) (v :: ws))) := rfl
      have hfun : (fun zs => d1Rec F.eval (u :: zs)) =
          (fun zs => prodAdd (F.eval (dsBar u :: zs))
            (prodSgn (sPar u) (d1Rec (shiftCochain u F).eval zs))) := by
        funext zs; rfl
      have hd : d1Rec F.eval (dsBar u :: v :: ws) =
          prodAdd (F.eval (dsBar (dsBar u) :: v :: ws))
            (prodSgn (!(sPar u)) (d1Rec (fun zs => F.eval (dsBar u :: zs)) (v :: ws))) := by
        simp only [d1Rec, sPar_dsBar]
      have h0 : F.eval (dsBar (dsBar u) :: v :: ws) = (0, 0) :=
        eval_zero_dsBar_dsBar F [] (v :: ws) u
      rw [h1, hfun, d1Rec_add, d1Rec_sgn, hd, h0, zero_prodAdd]
      rw [ih (q ^^ sPar u) (shiftCochain u F)]
      simp only [prodSgn_zero, prodAdd_zero]
      exact prodAdd_opp_sgn rfl _

theorem dInt_sq (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    dIntEval (q := !q) (dIntEval (q := q) F.eval) xs = (0, 0) := by
  have hfn : dIntEval (q := q) F.eval =
      fun ys => prodSub (dsProd A (F.eval ys)) (prodSgn q (d1Rec F.eval ys)) := rfl
  simp only [dIntEval]
  rw [dsProd_sub, dsProd_sgn, dsProd_dsProd, hfn, d1Rec_sub, d1Rec_sgn, d1Rec_dsProd, d1Rec_d1Rec]
  rcases dsProd A (d1Rec F.eval xs) with ⟨x0, x1⟩
  cases q <;> simp [prodSgn, prodSub, prodNeg]

def leftOuter (q : Bool) (F : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | u :: us => prodSgn (q && sPar u) (mProd A (abarVal u) (F us))

lemma bHochEval_eq (q : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    bHochEval (q := q) F xs =
      prodSub (prodAdd (leftOuter q F xs) (rightOuter F xs)) (prodSgn q (d2Rec F xs)) := by
  cases xs <;> simp [bHochEval, leftOuter, rightOuter, d2Rec]

lemma bHochEval_add (q : Bool) (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    bHochEval (q := q) (fun ys => prodAdd (F ys) (G ys)) xs =
      prodAdd (bHochEval (q := q) F xs) (bHochEval (q := q) G xs) := by
  cases xs with
  | nil => simp [bHochEval]
  | cons u us =>
    simp only [bHochEval, mProd_add_right, prodSgn_prodAdd]
    rw [rightOuter_add, d2Rec_add, prodSgn_prodAdd]
    rcases prodSgn (q && sPar u) (mProd A (abarVal u) (F us)) with ⟨a0, a1⟩
    rcases prodSgn (q && sPar u) (mProd A (abarVal u) (G us)) with ⟨b0, b1⟩
    rcases rightOuter F (u :: us) with ⟨c0, c1⟩
    rcases rightOuter G (u :: us) with ⟨d0, d1⟩
    rcases prodSgn q (d2Rec F (u :: us)) with ⟨e0, e1⟩
    rcases prodSgn q (d2Rec G (u :: us)) with ⟨f0, f1⟩
    simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel

lemma dIntEval_sub (q : Bool) (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    dIntEval (q := q) (fun ys => prodSub (F ys) (G ys)) xs =
      prodSub (dIntEval (q := q) F xs) (dIntEval (q := q) G xs) := by
  simp only [dIntEval, dsProd_sub, d1Rec_sub, prodSgn_prodSub]
  rcases dsProd A (F xs) with ⟨a0, a1⟩
  rcases dsProd A (G xs) with ⟨b0, b1⟩
  rcases prodSgn q (d1Rec F xs) with ⟨c0, c1⟩
  rcases prodSgn q (d1Rec G xs) with ⟨d0, d1⟩
  simp only [prodSub_mk, Prod.mk.injEq]; constructor <;> abel

lemma bHochEval_sub (q : Bool) (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    bHochEval (q := q) (fun ys => prodSub (F ys) (G ys)) xs =
      prodSub (bHochEval (q := q) F xs) (bHochEval (q := q) G xs) := by
  cases xs with
  | nil => simp [bHochEval]
  | cons u us =>
    simp only [bHochEval, mProd_sub_right, prodSgn_prodSub]
    rw [rightOuter_sub, d2Rec_sub, prodSgn_prodSub]
    rcases prodSgn (q && sPar u) (mProd A (abarVal u) (F us)) with ⟨a0, a1⟩
    rcases prodSgn (q && sPar u) (mProd A (abarVal u) (G us)) with ⟨b0, b1⟩
    rcases rightOuter F (u :: us) with ⟨c0, c1⟩
    rcases rightOuter G (u :: us) with ⟨d0, d1⟩
    rcases prodSgn q (d2Rec F (u :: us)) with ⟨e0, e1⟩
    rcases prodSgn q (d2Rec G (u :: us)) with ⟨f0, f1⟩
    simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel

lemma totalDiffEval_sub (q : Bool) (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    totalDiffEval (q := q) (fun ys => prodSub (F ys) (G ys)) xs =
      prodSub (totalDiffEval (q := q) F xs) (totalDiffEval (q := q) G xs) := by
  simp only [totalDiffEval, dIntEval_sub, bHochEval_sub]
  rcases dIntEval (q := q) F xs with ⟨a0, a1⟩
  rcases dIntEval (q := q) G xs with ⟨b0, b1⟩
  rcases bHochEval (q := q) F xs with ⟨c0, c1⟩
  rcases bHochEval (q := q) G xs with ⟨d0, d1⟩
  simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel

lemma dInt_leftOuter (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    prodAdd (dIntEval (q := !q) (leftOuter q F.eval) xs)
            (leftOuter (!q) (dIntEval (q := q) F.eval) xs) = (0, 0) := by
  cases xs with
  | nil => simp [dIntEval, leftOuter, d1Rec, dsProd, d0_zero, d1_zero]
  | cons u us =>
    simp only [dIntEval, leftOuter, d1Rec]
    rw [abarVal_dsBar, sPar_dsBar]
    rw [d1Rec_sgn, d1Rec_mProd_left]
    rw [dsProd_sgn, dsProd_mProd_homog A (isHomog_abarVal A u)]
    rw [mProd_sub_right, mProd_sgn_right]
    simp only [prodSgn_prodAdd, prodSgn_prodSub, prodSgn_prodNeg, prodSgn_prodSgn]
    set X := mProd A (dsProd A (abarVal u)) (F.eval us)
    set Y := mProd A (abarVal u) (dsProd A (F.eval us))
    set Z := mProd A (abarVal u) (d1Rec F.eval us)
    cases q <;> cases hsu : sPar u <;>
      simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
        Bool.true_xor, Bool.false_xor, prodSgn_true, prodSgn_false, prodNeg_neg]
    all_goals
      rcases X with ⟨x0, x1⟩; rcases Y with ⟨y0, y1⟩; rcases Z with ⟨z0, z1⟩
      simp only [prodAdd_mk, prodSub_mk, prodNeg_mk, Prod.mk.injEq]
      constructor <;> abel

lemma dInt_rightOuter :
    ∀ (xs : List (Abar A)) (q : Bool) (F : HochCochain A q),
      prodAdd (dIntEval (q := !q) (rightOuter F.eval) xs)
              (rightOuter (dIntEval (q := q) F.eval) xs) = (0, 0) := by
  intro xs
  induction xs with
  | nil =>
    intro q F
    simp [dIntEval, rightOuter, d1Rec, dsProd, d0_zero, d1_zero]
  | cons u us ih =>
    intro q F
    cases us with
    | nil =>
      simp only [dIntEval, rightOuter, d1Rec, prodSgn_zero, prodAdd_zero, abarVal_dsBar]
      rw [dsProd_mProd_homog A (isHomog_eval F [])]
      simp only [listSPar, Bool.xor_false, prodSub_eq, prodNeg_zero, prodAdd_zero]
      set P := mProd A (dsProd A (F.eval [])) (abarVal u)
      set Q := mProd A (F.eval []) (dsProd A (abarVal u))
      rcases P with ⟨p0, p1⟩; rcases Q with ⟨q0, q1⟩
      cases q <;> simp [prodAdd_mk, prodNeg_mk]
    | cons v ws =>
      have hro : rightOuter F.eval (u :: v :: ws) = rightOuter (shiftCochain u F).eval (v :: ws) := rfl
      have hro_d : rightOuter (dIntEval (q := q) F.eval) (u :: v :: ws) =
          rightOuter (fun zs => dIntEval (q := q) F.eval (u :: zs)) (v :: ws) := rfl
      have hd_shift : (fun zs => dIntEval (q := q) F.eval (u :: zs)) =
          (fun zs => prodSub (dIntEval (q := q ^^ sPar u) (shiftCochain u F).eval zs)
                             (prodSgn q (F.eval (dsBar u :: zs)))) := by
        funext zs
        simp only [dIntEval, d1Rec, shiftCochain]
        rw [prodSgn_prodAdd, prodSgn_prodSgn]
        rcases dsProd A (F.eval (u :: zs)) with ⟨a0, a1⟩
        rcases prodSgn q (F.eval (dsBar u :: zs)) with ⟨b0, b1⟩
        rcases prodSgn (q ^^ sPar u) (d1Rec (fun ts => F.eval (u :: ts)) zs) with ⟨c0, c1⟩
        simp only [prodAdd_mk, prodSub_mk, Prod.mk.injEq]
        constructor <;> abel
      have hro_d1 : d1Rec (rightOuter F.eval) (u :: v :: ws) =
          prodAdd (rightOuter (shiftCochain (dsBar u) F).eval (v :: ws))
                  (prodSgn (sPar u) (d1Rec (rightOuter (shiftCochain u F).eval) (v :: ws))) := rfl
      have hih := ih (q ^^ sPar u) (shiftCochain u F)
      simp only [dIntEval] at hih ⊢
      rw [hro, hro_d, hd_shift, rightOuter_sub, rightOuter_sgn, hro_d1]
      rw [prodSgn_prodAdd, prodSgn_prodSgn]
      have hnot : ((!q) ^^ sPar u) = !(q ^^ sPar u) := by cases q <;> cases sPar u <;> rfl
      rw [hnot]
      exact prodAdd_sub_cancel _ _ _ _ _ hih
        (by rw [prodAdd_comm]; exact prodAdd_prodSgn_not q _)

def mBarHead (u : Abar A) (F : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | y :: ys => F (mBar u y :: ys)

lemma d2Rec_cons (u : Abar A) (F : List (Abar A) → A0 × A1) (ys : List (Abar A)) :
    d2Rec F (u :: ys) = prodAdd (mBarHead u F ys) (prodSgn (sPar u) (d2Rec (fun zs => F (u :: zs)) ys)) := by
  cases ys <;> simp [d2Rec, mBarHead]

lemma d1Rec_mBarHead (u : Abar A) (F : List (Abar A) → A0 × A1) (v : Abar A) (ws : List (Abar A)) :
    d1Rec (mBarHead u F) (v :: ws) =
      prodAdd (F (mBar u (dsBar v) :: ws))
              (prodSgn (sPar v) (d1Rec (fun zs => F (mBar u v :: zs)) ws)) := by
  cases ws <;> simp [d1Rec, mBarHead]

lemma d2Rec_mBarHead (u : Abar A) (F : List (Abar A) → A0 × A1) (v : Abar A) (ws : List (Abar A)) :
    d2Rec (mBarHead u F) (v :: ws) =
      match ws with
      | [] => (0, 0)
      | w :: zs =>
          prodAdd (F (mBar u (mBar v w) :: zs))
                  (prodSgn (sPar v) (d2Rec (fun ts => F (mBar u v :: ts)) (w :: zs))) := by
  cases ws <;> simp [d2Rec, mBarHead]

lemma rightOuter_mBarHead (u : Abar A) (F : List (Abar A) → A0 × A1)
    (v w : Abar A) (zs : List (Abar A)) :
    rightOuter (mBarHead u F) (v :: w :: zs) =
      rightOuter (fun ts => F (mBar u v :: ts)) (w :: zs) := by
  cases zs <;> rfl

lemma dsBar_mBar_zero {q : Bool} (F : HochCochain A q) (u v : Abar A) (ws : List (Abar A)) :
    prodAdd (prodAdd (F.eval (dsBar (mBar u v) :: ws)) (F.eval (mBar (dsBar u) v :: ws)))
            (prodSgn (sPar u) (F.eval (mBar u (dsBar v) :: ws))) = (0, 0) := by
  rw [eval_prodSgn_head]
  have hp1 : abarPar (dsBar (mBar u v)) = abarPar (mBar (dsBar u) v) := by
    rw [abarPar_dsBar, abarPar_mBar, abarPar_mBar, abarPar_dsBar]
    cases abarPar u <;> cases abarPar v <;> rfl
  have hp2 : abarPar (dsBar (mBar u v)) =
      abarPar (if sPar u then abarSmul (-1 : R) (mBar u (dsBar v)) else mBar u (dsBar v)) := by
    cases hsu : sPar u
    · simp [abarPar_dsBar, abarPar_mBar]
    · simp [abarPar_abarSmul, abarPar_dsBar, abarPar_mBar]
  refine eval_three_sum_zero F [] ws _ _ _ hp1 hp2 ?_
  have hval3 : abarVal (if sPar u then abarSmul (-1 : R) (mBar u (dsBar v)) else mBar u (dsBar v)) =
      prodSgn (sPar u) (mProd A (abarVal u) (dsProd A (abarVal v))) := by
    cases hsu : sPar u
    · simp [abarVal_mBar, abarVal_dsBar]
    · simp only [↓reduceIte, abarVal_abarSmul, abarVal_mBar, abarVal_dsBar, prodSgn_true]
      rcases mProd A (abarVal u) (dsProd A (abarVal v)) with ⟨b0, b1⟩
      simp only [prodSmul, prodNeg_mk, Prod.mk.injEq]
      constructor
      · have hs := A.smul0_add_left 1 (-1) b0
        rw [add_neg_cancel, A.smul0_zero, A.smul0_one] at hs
        have := congrArg (fun t => -b0 + t) hs.symm
        simpa [← add_assoc, neg_add_cancel] using this
      · have hs := A.smul1_add_left 1 (-1) b1
        rw [add_neg_cancel, A.smul1_zero, A.smul1_one] at hs
        have := congrArg (fun t => -b1 + t) hs.symm
        simpa [← add_assoc, neg_add_cancel] using this
  rw [hval3, abarVal_dsBar, abarVal_mBar, abarVal_mBar, abarVal_dsBar]
  rw [dsProd_mProd_homog A (isHomog_abarVal A u)]
  set P := mProd A (dsProd A (abarVal u)) (abarVal v)
  set Q := mProd A (abarVal u) (dsProd A (abarVal v))
  rcases P with ⟨p0, p1⟩; rcases Q with ⟨q0, q1⟩
  cases sPar u <;> simp [prodAdd_mk, prodNeg_mk]

lemma d1Rec_d2Rec_add :
    ∀ (xs : List (Abar A)) (q : Bool) (F : HochCochain A q),
      prodAdd (d1Rec (d2Rec F.eval) xs) (d2Rec (d1Rec F.eval) xs) = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro q F; simp [d1Rec, d2Rec, prodAdd_zero]
  | cons u us ih =>
    intro q F
    cases us with
    | nil => simp [d1Rec, d2Rec, prodAdd_zero, prodSgn_zero]
    | cons v ws =>
      have h1 : d1Rec (d2Rec F.eval) (u :: v :: ws) =
          prodAdd (d2Rec F.eval (dsBar u :: v :: ws))
            (prodSgn (sPar u) (d1Rec (fun ys => d2Rec F.eval (u :: ys)) (v :: ws))) := rfl
      have hfun1 : (fun ys => d2Rec F.eval (u :: ys)) =
          (fun ys => prodAdd (mBarHead u F.eval ys)
            (prodSgn (sPar u) (d2Rec (fun ts => F.eval (u :: ts)) ys))) := by
        funext ys; exact d2Rec_cons u F.eval ys
      have h2 : d2Rec (d1Rec F.eval) (u :: v :: ws) =
          prodAdd (d1Rec F.eval (mBar u v :: ws))
            (prodSgn (sPar u) (d2Rec (fun ys => d1Rec F.eval (u :: ys)) (v :: ws))) := rfl
      have hfun2 : (fun ys => d1Rec F.eval (u :: ys)) =
          (fun ys => prodAdd (F.eval (dsBar u :: ys))
            (prodSgn (sPar u) (d1Rec (fun ts => F.eval (u :: ts)) ys))) := by
        funext ys; rfl
      rw [h1, hfun1, d1Rec_add, d1Rec_sgn, d1Rec_mBarHead]
      rw [h2, hfun2, d2Rec_add, d2Rec_sgn]
      have hds : d2Rec F.eval (dsBar u :: v :: ws) =
          prodAdd (F.eval (mBar (dsBar u) v :: ws))
            (prodSgn (!(sPar u)) (d2Rec (fun ys => F.eval (dsBar u :: ys)) (v :: ws))) := by
        simp only [d2Rec, sPar_dsBar]
      have hm : d1Rec F.eval (mBar u v :: ws) =
          prodAdd (F.eval (dsBar (mBar u v) :: ws))
            (prodSgn (!(sPar u ^^ sPar v)) (d1Rec (fun zs => F.eval (mBar u v :: zs)) ws)) := by
        simp only [d1Rec, sPar_mBar]
      rw [hds, hm]
      simp only [prodSgn_prodAdd, prodSgn_prodSgn, Bool.xor_self, prodSgn_false]
      have hhead := dsBar_mBar_zero F u v ws
      have hih : prodAdd (d1Rec (d2Rec (fun ts => F.eval (u :: ts))) (v :: ws))
                         (d2Rec (d1Rec (fun ts => F.eval (u :: ts))) (v :: ws)) = (0, 0) :=
        ih (q ^^ sPar u) (shiftCochain u F)
      set T1 := d2Rec (fun ys => F.eval (dsBar u :: ys)) (v :: ws)
      set T2 := d1Rec (fun zs => F.eval (mBar u v :: zs)) ws
      have hT1 : prodAdd (prodSgn (!(sPar u)) T1) (prodSgn (sPar u) T1) = (0, 0) :=
        prodAdd_opp_sgn rfl T1
      have hT2 : prodAdd (prodSgn (sPar u ^^ sPar v) T2) (prodSgn (!(sPar u ^^ sPar v)) T2) = (0, 0) := by
        rw [prodAdd_comm]; exact prodAdd_opp_sgn rfl T2
      have hh1 := congrArg Prod.fst hhead
      have hh2 := congrArg Prod.snd hhead
      have hi1 := congrArg Prod.fst hih
      have hi2 := congrArg Prod.snd hih
      have ht11 := congrArg Prod.fst hT1
      have ht12 := congrArg Prod.snd hT1
      have ht21 := congrArg Prod.fst hT2
      have ht22 := congrArg Prod.snd hT2
      simp only [prodAdd] at hh1 hh2 hi1 hi2 ht11 ht12 ht21 ht22 ⊢
      refine Prod.ext ?_ ?_
      · calc ((F.eval (mBar (dsBar u) v :: ws)).1 + (prodSgn (!(sPar u)) T1).1 +
              ((prodSgn (sPar u) (F.eval (mBar u (dsBar v) :: ws))).1 + (prodSgn (sPar u ^^ sPar v) T2).1 +
               (d1Rec (d2Rec (fun ts => F.eval (u :: ts))) (v :: ws)).1)) +
              ((F.eval (dsBar (mBar u v) :: ws)).1 + (prodSgn (!(sPar u ^^ sPar v)) T2).1 +
               ((prodSgn (sPar u) T1).1 + (d2Rec (d1Rec (fun ts => F.eval (u :: ts))) (v :: ws)).1))
            = ((F.eval (dsBar (mBar u v) :: ws)).1 + (F.eval (mBar (dsBar u) v :: ws)).1 +
               (prodSgn (sPar u) (F.eval (mBar u (dsBar v) :: ws))).1) +
              ((prodSgn (!(sPar u)) T1).1 + (prodSgn (sPar u) T1).1) +
              ((prodSgn (sPar u ^^ sPar v) T2).1 + (prodSgn (!(sPar u ^^ sPar v)) T2).1) +
              ((d1Rec (d2Rec (fun ts => F.eval (u :: ts))) (v :: ws)).1 +
               (d2Rec (d1Rec (fun ts => F.eval (u :: ts))) (v :: ws)).1) := by abel
          _ = 0 + 0 + 0 + 0 := by rw [hh1, ht11, ht21, hi1]
          _ = 0 := by abel
      · calc ((F.eval (mBar (dsBar u) v :: ws)).2 + (prodSgn (!(sPar u)) T1).2 +
              ((prodSgn (sPar u) (F.eval (mBar u (dsBar v) :: ws))).2 + (prodSgn (sPar u ^^ sPar v) T2).2 +
               (d1Rec (d2Rec (fun ts => F.eval (u :: ts))) (v :: ws)).2)) +
              ((F.eval (dsBar (mBar u v) :: ws)).2 + (prodSgn (!(sPar u ^^ sPar v)) T2).2 +
               ((prodSgn (sPar u) T1).2 + (d2Rec (d1Rec (fun ts => F.eval (u :: ts))) (v :: ws)).2))
            = ((F.eval (dsBar (mBar u v) :: ws)).2 + (F.eval (mBar (dsBar u) v :: ws)).2 +
               (prodSgn (sPar u) (F.eval (mBar u (dsBar v) :: ws))).2) +
              ((prodSgn (!(sPar u)) T1).2 + (prodSgn (sPar u) T1).2) +
              ((prodSgn (sPar u ^^ sPar v) T2).2 + (prodSgn (!(sPar u ^^ sPar v)) T2).2) +
              ((d1Rec (d2Rec (fun ts => F.eval (u :: ts))) (v :: ws)).2 +
               (d2Rec (d1Rec (fun ts => F.eval (u :: ts))) (v :: ws)).2) := by abel
          _ = 0 + 0 + 0 + 0 := by rw [hh2, ht12, ht22, hi2]
          _ = 0 := by abel

theorem dInt_bHoch_add (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    prodAdd (dIntEval (q := !q) (bHochEval (q := q) F.eval) xs)
            (bHochEval (q := !q) (dIntEval (q := q) F.eval) xs) = (0, 0) := by
  have h1 : dIntEval (q := !q) (bHochEval (q := q) F.eval) xs =
      prodSub (prodAdd (dIntEval (q := !q) (leftOuter q F.eval) xs)
                       (dIntEval (q := !q) (rightOuter F.eval) xs))
              (prodSgn q (dIntEval (q := !q) (d2Rec F.eval) xs)) := by
    simp only [dIntEval]
    have hfn : bHochEval (q := q) F.eval =
        fun ys => prodSub (prodAdd (leftOuter q F.eval ys) (rightOuter F.eval ys))
                          (prodSgn q (d2Rec F.eval ys)) := by
      funext ys; exact bHochEval_eq q F.eval ys
    rw [hfn, dsProd_sub, dsProd_add, dsProd_sgn, d1Rec_sub, d1Rec_add, d1Rec_sgn]
    simp only [prodSgn_prodSub, prodSgn_prodAdd, prodSgn_prodSgn]
    have hqb : (q ^^ !q) = true := by cases q <;> rfl
    have hbq : (!q ^^ q) = true := by cases q <;> rfl
    rw [hqb, hbq]
    simp only [prodAdd, prodSub]
    refine Prod.ext ?_ ?_ <;> abel
  have h2 : bHochEval (q := !q) (dIntEval (q := q) F.eval) xs =
      prodSub (prodAdd (leftOuter (!q) (dIntEval (q := q) F.eval) xs)
                       (rightOuter (dIntEval (q := q) F.eval) xs))
              (prodSgn (!q) (d2Rec (dIntEval (q := q) F.eval) xs)) :=
    bHochEval_eq (!q) (dIntEval (q := q) F.eval) xs
  have hl := dInt_leftOuter q F xs
  have hr := dInt_rightOuter xs q F
  have hd : prodAdd (prodNeg (prodSgn q (dIntEval (q := !q) (d2Rec F.eval) xs)))
                    (prodNeg (prodSgn (!q) (d2Rec (dIntEval (q := q) F.eval) xs))) = (0, 0) := by
    have hfn : dIntEval (q := q) F.eval =
        fun ys => prodSub (dsProd A (F.eval ys)) (prodSgn q (d1Rec F.eval ys)) := rfl
    rw [hfn]
    simp only [dIntEval, d2Rec_sub, d2Rec_sgn, d2Rec_dsProd]
    rw [prodSgn_prodSub, prodSgn_prodSgn, prodSgn_prodSub, prodSgn_prodSgn]
    have hqb : (q ^^ !q) = true := by cases q <;> rfl
    have hbq : (!q ^^ q) = true := by cases q <;> rfl
    rw [hqb, hbq, prodSgn_true, prodSgn_true]
    have hds := prodAdd_prodSgn_not q (dsProd A (d2Rec F.eval xs))
    have hd12 := d1Rec_d2Rec_add xs q F
    have hds1 := congrArg Prod.fst hds
    have hds2 := congrArg Prod.snd hds
    have hd12_1 := congrArg Prod.fst hd12
    have hd12_2 := congrArg Prod.snd hd12
    simp only [prodSub, prodNeg, prodAdd] at hds1 hds2 hd12_1 hd12_2 ⊢
    refine Prod.ext ?_ ?_
    · calc -((prodSgn q (dsProd A (d2Rec F.eval xs))).1 - -(d1Rec (d2Rec F.eval) xs).1) +
          -((prodSgn (!q) (dsProd A (d2Rec F.eval xs))).1 - -(d2Rec (d1Rec F.eval) xs).1)
        = -((prodSgn q (dsProd A (d2Rec F.eval xs))).1 + (prodSgn (!q) (dsProd A (d2Rec F.eval xs))).1) -
          ((d1Rec (d2Rec F.eval) xs).1 + (d2Rec (d1Rec F.eval) xs).1) := by abel
      _ = -0 - 0 := by rw [hds1, hd12_1]
      _ = 0 := by abel
    · calc -((prodSgn q (dsProd A (d2Rec F.eval xs))).2 - -(d1Rec (d2Rec F.eval) xs).2) +
          -((prodSgn (!q) (dsProd A (d2Rec F.eval xs))).2 - -(d2Rec (d1Rec F.eval) xs).2)
        = -((prodSgn q (dsProd A (d2Rec F.eval xs))).2 + (prodSgn (!q) (dsProd A (d2Rec F.eval xs))).2) -
          ((d1Rec (d2Rec F.eval) xs).2 + (d2Rec (d1Rec F.eval) xs).2) := by abel
      _ = -0 - 0 := by rw [hds2, hd12_2]
      _ = 0 := by abel
  rw [h1, h2]
  have hl1 := congrArg Prod.fst hl
  have hl2 := congrArg Prod.snd hl
  have hr1 := congrArg Prod.fst hr
  have hr2 := congrArg Prod.snd hr
  have hd1 := congrArg Prod.fst hd
  have hd2 := congrArg Prod.snd hd
  simp only [prodAdd, prodSub, prodNeg] at hl1 hl2 hr1 hr2 hd1 hd2 ⊢
  refine Prod.ext ?_ ?_
  · calc ((dIntEval (q := !q) (leftOuter q F.eval) xs).1 + (dIntEval (q := !q) (rightOuter F.eval) xs).1 -
        (prodSgn q (dIntEval (q := !q) (d2Rec F.eval) xs)).1) +
        ((leftOuter (!q) (dIntEval (q := q) F.eval) xs).1 + (rightOuter (dIntEval (q := q) F.eval) xs).1 -
        (prodSgn (!q) (d2Rec (dIntEval (q := q) F.eval) xs)).1)
      = ((dIntEval (q := !q) (leftOuter q F.eval) xs).1 + (leftOuter (!q) (dIntEval (q := q) F.eval) xs).1) +
        ((dIntEval (q := !q) (rightOuter F.eval) xs).1 + (rightOuter (dIntEval (q := q) F.eval) xs).1) +
        (-(prodSgn q (dIntEval (q := !q) (d2Rec F.eval) xs)).1 +
         -(prodSgn (!q) (d2Rec (dIntEval (q := q) F.eval) xs)).1) := by abel
    _ = 0 + 0 + 0 := by rw [hl1, hr1, hd1]
    _ = 0 := by abel
  · calc ((dIntEval (q := !q) (leftOuter q F.eval) xs).2 + (dIntEval (q := !q) (rightOuter F.eval) xs).2 -
        (prodSgn q (dIntEval (q := !q) (d2Rec F.eval) xs)).2) +
        ((leftOuter (!q) (dIntEval (q := q) F.eval) xs).2 + (rightOuter (dIntEval (q := q) F.eval) xs).2 -
        (prodSgn (!q) (d2Rec (dIntEval (q := q) F.eval) xs)).2)
      = ((dIntEval (q := !q) (leftOuter q F.eval) xs).2 + (leftOuter (!q) (dIntEval (q := q) F.eval) xs).2) +
        ((dIntEval (q := !q) (rightOuter F.eval) xs).2 + (rightOuter (dIntEval (q := q) F.eval) xs).2) +
        (-(prodSgn q (dIntEval (q := !q) (d2Rec F.eval) xs)).2 +
         -(prodSgn (!q) (d2Rec (dIntEval (q := q) F.eval) xs)).2) := by abel
    _ = 0 + 0 + 0 := by rw [hl2, hr2, hd2]
    _ = 0 := by abel

lemma mBar_assoc_zero {q : Bool} (F : HochCochain A q) (u v w : Abar A) (zs : List (Abar A)) :
    prodAdd (F.eval (mBar (mBar u v) w :: zs))
            (prodSgn (sPar u) (F.eval (mBar u (mBar v w) :: zs))) = (0, 0) := by
  rw [eval_prodSgn_head]
  have hp : abarPar (mBar (mBar u v) w) =
      abarPar (if sPar u then abarSmul (-1 : R) (mBar u (mBar v w)) else mBar u (mBar v w)) := by
    cases hsu : sPar u <;> simp [abarPar_abarSmul, abarPar_mBar]
  refine eval_pair_sum_zero F [] zs _ _ hp ?_
  have hval : abarVal (if sPar u then abarSmul (-1 : R) (mBar u (mBar v w)) else mBar u (mBar v w)) =
      prodSgn (sPar u) (mProd A (abarVal u) (mProd A (abarVal v) (abarVal w))) := by
    cases hsu : sPar u
    · simp [abarVal_mBar]
    · simp only [↓reduceIte, abarVal_abarSmul, abarVal_mBar, prodSgn_true]
      rcases mProd A (abarVal u) (mProd A (abarVal v) (abarVal w)) with ⟨b0, b1⟩
      simp only [prodSmul, prodNeg_mk, Prod.mk.injEq]
      constructor
      · have hs := A.smul0_add_left 1 (-1) b0
        rw [add_neg_cancel, A.smul0_zero, A.smul0_one] at hs
        have := congrArg (fun t => -b0 + t) hs.symm
        simpa [← add_assoc, neg_add_cancel] using this
      · have hs := A.smul1_add_left 1 (-1) b1
        rw [add_neg_cancel, A.smul1_zero, A.smul1_one] at hs
        have := congrArg (fun t => -b1 + t) hs.symm
        simpa [← add_assoc, neg_add_cancel] using this
  rw [hval, abarVal_mBar, abarVal_mBar]
  rw [mProd_assoc_homog A (isHomog_abarVal A u)]
  exact prodAdd_opp_sgn rfl _

lemma d2Rec_d2Rec :
    ∀ (xs : List (Abar A)) (q : Bool) (F : HochCochain A q),
      d2Rec (d2Rec F.eval) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro q F; rfl
  | cons u us ih =>
    intro q F
    cases us with
    | nil => rfl
    | cons v ws =>
      cases ws with
      | nil => simp [d2Rec]
      | cons w zs =>
        have h1 : d2Rec (d2Rec F.eval) (u :: v :: w :: zs) =
            prodAdd (d2Rec F.eval (mBar u v :: w :: zs))
              (prodSgn (sPar u) (d2Rec (fun ys => d2Rec F.eval (u :: ys)) (v :: w :: zs))) := rfl
        have hfun : (fun ys => d2Rec F.eval (u :: ys)) =
            (fun ys => prodAdd (mBarHead u F.eval ys)
              (prodSgn (sPar u) (d2Rec (shiftCochain u F).eval ys))) := by
          funext ys; exact d2Rec_cons u F.eval ys
        have hm : d2Rec F.eval (mBar u v :: w :: zs) =
            prodAdd (F.eval (mBar (mBar u v) w :: zs))
              (prodSgn (!(sPar u ^^ sPar v)) (d2Rec (fun ts => F.eval (mBar u v :: ts)) (w :: zs))) := by
          simp only [d2Rec, sPar_mBar]
        rw [h1, hfun, d2Rec_add, d2Rec_sgn, d2Rec_mBarHead, hm]
        rw [ih (q ^^ sPar u) (shiftCochain u F)]
        simp only [prodSgn_zero, prodAdd_zero, prodSgn_prodAdd, prodSgn_prodSgn]
        have hhead := mBar_assoc_zero F u v w zs
        set T := d2Rec (fun ts => F.eval (mBar u v :: ts)) (w :: zs)
        have hT : prodAdd (prodSgn (!(sPar u ^^ sPar v)) T) (prodSgn (sPar u ^^ sPar v) T) = (0, 0) :=
          prodAdd_opp_sgn rfl T
        have hhead1 := congrArg Prod.fst hhead
        have hhead2 := congrArg Prod.snd hhead
        have hT1 := congrArg Prod.fst hT
        have hT2 := congrArg Prod.snd hT
        simp only [prodAdd] at hhead1 hhead2 hT1 hT2 ⊢
        refine Prod.ext ?_ ?_
        · calc ((F.eval (mBar (mBar u v) w :: zs)).1 + (prodSgn (!(sPar u ^^ sPar v)) T).1) +
              ((prodSgn (sPar u) (F.eval (mBar u (mBar v w) :: zs))).1 + (prodSgn (sPar u ^^ sPar v) T).1)
            = ((F.eval (mBar (mBar u v) w :: zs)).1 + (prodSgn (sPar u) (F.eval (mBar u (mBar v w) :: zs))).1) +
              ((prodSgn (!(sPar u ^^ sPar v)) T).1 + (prodSgn (sPar u ^^ sPar v) T).1) := by abel
          _ = 0 + 0 := by rw [hhead1, hT1]
          _ = 0 := add_zero 0
        · calc ((F.eval (mBar (mBar u v) w :: zs)).2 + (prodSgn (!(sPar u ^^ sPar v)) T).2) +
              ((prodSgn (sPar u) (F.eval (mBar u (mBar v w) :: zs))).2 + (prodSgn (sPar u ^^ sPar v) T).2)
            = ((F.eval (mBar (mBar u v) w :: zs)).2 + (prodSgn (sPar u) (F.eval (mBar u (mBar v w) :: zs))).2) +
              ((prodSgn (!(sPar u ^^ sPar v)) T).2 + (prodSgn (sPar u ^^ sPar v) T).2) := by abel
          _ = 0 + 0 := by rw [hhead2, hT2]
          _ = 0 := add_zero 0

lemma rightOuter_d2Rec_cancel :
    ∀ (xs : List (Abar A)) (q : Bool) (F : HochCochain A q),
      prodAdd (rightOuter (rightOuter F.eval) xs)
        (prodAdd (prodSgn (!q) (rightOuter (d2Rec F.eval) xs))
                 (prodSgn q (d2Rec (rightOuter F.eval) xs))) = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro q F; simp [rightOuter, d2Rec]
  | cons u us ih =>
    intro q F
    cases us with
    | nil =>
      simp only [rightOuter, d2Rec, mProd_zero_left, prodSgn_zero, prodAdd_zero]
    | cons v ws =>
      cases ws with
      | nil =>
        simp only [rightOuter, d2Rec, mProd_zero_left, prodSgn_zero, zero_prodAdd, prodAdd_zero]
        rw [mProd_assoc_homog A (isHomog_eval F []), ← abarVal_mBar]
        simp only [listSPar, Bool.xor_false]
        exact prodAdd_opp_sgn rfl _
      | cons w zs =>
        have hrr : rightOuter (rightOuter F.eval) (u :: v :: w :: zs) =
            rightOuter (rightOuter (shiftCochain u F).eval) (v :: w :: zs) := rfl
        have hrd : rightOuter (d2Rec F.eval) (u :: v :: w :: zs) =
            rightOuter (fun ys => d2Rec F.eval (u :: ys)) (v :: w :: zs) := rfl
        have hfun : (fun ys => d2Rec F.eval (u :: ys)) =
            (fun ys => prodAdd (mBarHead u F.eval ys)
              (prodSgn (sPar u) (d2Rec (shiftCochain u F).eval ys))) := by
          funext ys; exact d2Rec_cons u F.eval ys
        let B : A0 × A1 := rightOuter (fun ts => F.eval (mBar u v :: ts)) (w :: zs)
        have hdr : d2Rec (rightOuter F.eval) (u :: v :: w :: zs) =
            prodAdd B (prodSgn (sPar u) (d2Rec (rightOuter (shiftCochain u F).eval) (v :: w :: zs))) := rfl
        rw [hrr, hrd, hfun, rightOuter_add, rightOuter_sgn, rightOuter_mBarHead, hdr]
        rw [prodSgn_prodAdd, prodSgn_prodAdd, prodSgn_prodSgn, prodSgn_prodSgn]
        have hih := ih (q ^^ sPar u) (shiftCochain u F)
        have hnot : (!q ^^ sPar u) = !(q ^^ sPar u) := by cases q <;> cases sPar u <;> rfl
        rw [hnot]
        have hB : prodAdd (prodSgn (!q) B) (prodSgn q B) = (0, 0) := by
          rw [prodAdd_comm]; exact prodAdd_prodSgn_not q B
        have hih1 := congrArg Prod.fst hih; have hih2 := congrArg Prod.snd hih
        have hB1 := congrArg Prod.fst hB; have hB2 := congrArg Prod.snd hB
        dsimp only [B] at hB1 hB2
        simp only [prodAdd] at hih1 hih2 hB1 hB2 ⊢
        refine Prod.ext ?_ ?_
        · calc _ = ((rightOuter (rightOuter (shiftCochain u F).eval) (v :: w :: zs)).1 +
                    ((prodSgn (!(q ^^ sPar u)) (rightOuter (d2Rec (shiftCochain u F).eval) (v :: w :: zs))).1 +
                     (prodSgn (q ^^ sPar u) (d2Rec (rightOuter (shiftCochain u F).eval) (v :: w :: zs))).1)) +
                   ((prodSgn (!q) (rightOuter (fun ts => F.eval (mBar u v :: ts)) (w :: zs))).1 +
                    (prodSgn q (rightOuter (fun ts => F.eval (mBar u v :: ts)) (w :: zs))).1) := by dsimp only [B]; abel
            _ = 0 + 0 := by rw [hih1, hB1]
            _ = 0 := add_zero 0
        · calc _ = ((rightOuter (rightOuter (shiftCochain u F).eval) (v :: w :: zs)).2 +
                    ((prodSgn (!(q ^^ sPar u)) (rightOuter (d2Rec (shiftCochain u F).eval) (v :: w :: zs))).2 +
                     (prodSgn (q ^^ sPar u) (d2Rec (rightOuter (shiftCochain u F).eval) (v :: w :: zs))).2)) +
                   ((prodSgn (!q) (rightOuter (fun ts => F.eval (mBar u v :: ts)) (w :: zs))).2 +
                    (prodSgn q (rightOuter (fun ts => F.eval (mBar u v :: ts)) (w :: zs))).2) := by dsimp only [B]; abel
            _ = 0 + 0 := by rw [hih2, hB2]
            _ = 0 := add_zero 0

theorem bHoch_sq (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    bHochEval (q := !q) (bHochEval (q := q) F.eval) xs = (0, 0) := by
  cases xs with
  | nil => rfl
  | cons u us =>
    cases us with
    | nil =>
      simp [bHochEval, rightOuter, d2Rec, mProd_zero_right, mProd_zero_left]
    | cons v ws =>
      have hb_eq : (bHochEval (q := q) F.eval) =
          fun ys => prodSub (prodAdd (leftOuter q F.eval ys) (rightOuter F.eval ys))
                            (prodSgn q (d2Rec F.eval ys)) := by
        funext ys; exact bHochEval_eq q F.eval ys
      rw [bHochEval_eq (!q)]
      have hL : leftOuter (!q) (bHochEval (q := q) F.eval) (u :: v :: ws) =
          prodAdd
            (prodSub (prodSgn (!q && sPar u) (mProd A (abarVal u) (leftOuter q F.eval (v :: ws))))
                     (prodSgn (!q && sPar u) (mProd A (abarVal u) (prodSgn q (d2Rec F.eval (v :: ws))))))
            (prodSgn (!q && sPar u) (mProd A (abarVal u) (rightOuter F.eval (v :: ws)))) := by
        simp only [leftOuter, hb_eq, mProd_sub_right, mProd_add_right, prodSgn_prodSub, prodSgn_prodAdd]
        refine Prod.ext ?_ ?_ <;> (simp only [prodAdd, prodSub]; abel)
      have hR : rightOuter (bHochEval (q := q) F.eval) (u :: v :: ws) =
          prodSub (prodAdd (rightOuter (leftOuter q F.eval) (u :: v :: ws))
                           (rightOuter (rightOuter F.eval) (u :: v :: ws)))
                  (prodSgn q (rightOuter (d2Rec F.eval) (u :: v :: ws))) := by
        rw [hb_eq, rightOuter_sub, rightOuter_add, rightOuter_sgn]
      have hD : prodSgn (!q) (d2Rec (bHochEval (q := q) F.eval) (u :: v :: ws)) =
          prodSub (prodAdd (prodSgn (!q) (d2Rec (leftOuter q F.eval) (u :: v :: ws)))
                           (prodSgn (!q) (d2Rec (rightOuter F.eval) (u :: v :: ws))))
                  (prodSgn (!q) (prodSgn q (d2Rec (d2Rec F.eval) (u :: v :: ws)))) := by
        rw [hb_eq, d2Rec_sub, d2Rec_add, d2Rec_sgn, prodSgn_prodSub, prodSgn_prodAdd]
      rw [d2Rec_d2Rec] at hD
      simp only [prodSgn_zero, prodSub_zero] at hD
      have hRL : prodAdd (prodSgn (!q && sPar u) (mProd A (abarVal u) (rightOuter F.eval (v :: ws))))
                         (rightOuter (leftOuter q F.eval) (u :: v :: ws)) = (0, 0) := by
        have hro : rightOuter (leftOuter q F.eval) (u :: v :: ws) =
            rightOuter (fun zs => prodSgn (q && sPar u) (mProd A (abarVal u) (F.eval zs))) (v :: ws) := rfl
        rw [hro, rightOuter_sgn, rightOuter_mProd_left (isHomog_abarVal A u), prodSgn_prodSgn]
        refine prodAdd_opp_sgn ?_ _
        cases q <;> cases sPar u <;> rfl
      have hLL_D : prodAdd
          (prodSub (prodSgn (!q && sPar u) (mProd A (abarVal u) (leftOuter q F.eval (v :: ws))))
                   (prodSgn (!q && sPar u) (mProd A (abarVal u) (prodSgn q (d2Rec F.eval (v :: ws))))))
          (prodNeg (prodSgn (!q) (d2Rec (leftOuter q F.eval) (u :: v :: ws)))) = (0, 0) := by
        have hd2 : d2Rec (leftOuter q F.eval) (u :: v :: ws) =
            prodAdd (prodSgn (q && !(sPar u ^^ sPar v)) (mProd A (mProd A (abarVal u) (abarVal v)) (F.eval ws)))
                    (prodSgn (sPar u ^^ (q && sPar u)) (mProd A (abarVal u) (d2Rec F.eval (v :: ws)))) := by
          simp only [d2Rec, leftOuter, sPar_mBar, abarVal_mBar]
          rw [d2Rec_sgn, d2Rec_mProd_left, prodSgn_prodSgn]
        rw [hd2, prodSgn_prodAdd, prodSgn_prodSgn, prodSgn_prodSgn]
        rw [leftOuter, mProd_sgn_right, prodSgn_prodSgn]
        rw [mProd_sgn_right, prodSgn_prodSgn]
        rw [mProd_assoc_homog A (isHomog_abarVal A u), prodSgn_prodSgn]
        set M1 := mProd A (abarVal u) (mProd A (abarVal v) (F.eval ws))
        set M2 := mProd A (abarVal u) (d2Rec F.eval (v :: ws))
        rcases M1 with ⟨m10, m11⟩; rcases M2 with ⟨m20, m21⟩
        cases q <;> cases sPar u <;> cases sPar v <;>
          simp [prodAdd_mk, prodSub_mk, prodNeg_mk] <;> constructor <;> abel
      have hRR_D := rightOuter_d2Rec_cancel (u :: v :: ws) q F
      rw [prodSgn_not q (rightOuter (d2Rec F.eval) (u :: v :: ws))] at hRR_D
      have hnot_q : prodSgn (!(!q)) (d2Rec (rightOuter F.eval) (u :: v :: ws)) =
          prodSgn q (d2Rec (rightOuter F.eval) (u :: v :: ws)) := by
        cases q <;> rfl
      rw [← hnot_q, prodSgn_not (!q) (d2Rec (rightOuter F.eval) (u :: v :: ws))] at hRR_D
      rw [hL, hR, hD]
      exact prodAdd_7_cancel _ _ _ _ _ _ _ hLL_D hRL hRR_D

lemma dIntEval_add (q : Bool) (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    dIntEval (q := q) (fun ys => prodAdd (F ys) (G ys)) xs =
      prodAdd (dIntEval (q := q) F xs) (dIntEval (q := q) G xs) := by
  simp only [dIntEval, dsProd_add, d1Rec_add, prodSgn_prodAdd]
  refine Prod.ext ?_ ?_ <;> (simp only [prodAdd, prodSub]; abel)

theorem totalDiff_sq (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    totalDiffEval (q := !q) (totalDiffEval (q := q) F.eval) xs = (0, 0) := by
  have hfn : totalDiffEval (q := q) F.eval =
      fun ys => prodAdd (dIntEval (q := q) F.eval ys) (bHochEval (q := q) F.eval ys) := by
    funext ys; rfl
  have hd_add : dIntEval (q := !q) (fun ys => prodAdd (dIntEval (q := q) F.eval ys) (bHochEval (q := q) F.eval ys)) xs =
      prodAdd (dIntEval (q := !q) (dIntEval (q := q) F.eval) xs)
              (dIntEval (q := !q) (bHochEval (q := q) F.eval) xs) :=
    dIntEval_add (!q) (dIntEval (q := q) F.eval) (bHochEval (q := q) F.eval) xs
  have hb_add : bHochEval (q := !q) (fun ys => prodAdd (dIntEval (q := q) F.eval ys) (bHochEval (q := q) F.eval ys)) xs =
      prodAdd (bHochEval (q := !q) (dIntEval (q := q) F.eval) xs)
              (bHochEval (q := !q) (bHochEval (q := q) F.eval) xs) :=
    bHochEval_add (!q) (dIntEval (q := q) F.eval) (bHochEval (q := q) F.eval) xs
  simp only [totalDiffEval]
  rw [hfn, hd_add, hb_add, dInt_sq, bHoch_sq, zero_prodAdd, prodAdd_zero, dInt_bHoch_add]

lemma rightOuter_eq_zero_of_tail_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (hF : ∀ zs, zs ≠ [] → F zs = (0, 0)) :
    ∀ (u v : Abar A) (ws : List (Abar A)), rightOuter F (u :: v :: ws) = (0, 0) := by
  intro u v ws
  induction ws generalizing u v F with
  | nil => simp [rightOuter, hF [u] (by simp), mProd_zero_left]
  | cons w ws ih =>
    exact ih (fun ts => F (u :: ts)) (fun ts _ => hF (u :: ts) (by simp)) v w

lemma d2Rec_eq_zero_of_tail_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (hF : ∀ zs, zs ≠ [] → F zs = (0, 0)) :
    ∀ (xs : List (Abar A)), d2Rec F xs = (0, 0) := by
  intro xs
  induction xs generalizing F with
  | nil => rfl
  | cons y ys' ih =>
    cases ys' with
    | nil => rfl
    | cons z zs' =>
      simp only [d2Rec, hF (mBar y z :: zs') (by simp), zero_prodAdd]
      rw [ih (fun ts => F (y :: ts)) (fun ts _ => hF (y :: ts) (by simp)), prodSgn_zero]

lemma embed0Even_bHoch (a : A0) (xs : List (Abar A)) :
    bHochEval (q := true) (embed0Even (A := A) a).eval xs = (0, 0) := by
  cases xs with
  | nil => rfl
  | cons u us =>
    cases us with
    | nil =>
      simp only [bHochEval, embed0Even, d2Rec, prodSgn_zero, prodSub_zero, rightOuter]
      cases u with
      | inl x =>
        simp only [sPar, abarPar, Bool.not_false, Bool.and_self, abarVal, prodSgn_true,
          mProd, mul01_zero_right, sub_zero, mul11_zero_right,
          prodNeg_mk, neg_zero, prodAdd_mk, add_zero, A.mul00_comm x.1 a,
          neg_add_cancel]
      | inr y =>
        simp only [sPar, abarPar, Bool.not_true, Bool.and_false, abarVal, prodSgn_false,
          mProd, mul00_zero_left, mul00_zero_right, mul01_zero_right, zero_sub,
          mul11_zero_left, mul11_zero_right, sub_zero, prodAdd_mk,
          add_zero, neg_add_cancel]
    | cons v ws =>
      have htail : ∀ zs : List (Abar A), zs ≠ [] → (embed0Even (A := A) a).eval zs = (0, 0) :=
        fun zs hzs => by cases zs with | nil => exact absurd rfl hzs | cons _ _ => rfl
      have hro := rightOuter_eq_zero_of_tail_zero (embed0Even (A := A) a).eval htail u v ws
      have hd2 := d2Rec_eq_zero_of_tail_zero (embed0Even (A := A) a).eval htail (u :: v :: ws)
      simp only [bHochEval, hro, hd2, prodSgn_zero, prodSub_zero]
      rw [htail (v :: ws) (by simp), mProd_zero_right, prodSgn_zero, zero_prodAdd]

lemma embed0Even_totalDiff (a : A0) (xs : List (Abar A)) :
    totalDiffEval (q := true) (embed0Even (A := A) a).eval xs =
      (embed0Odd (A := A) (-(A.d0 a))).eval xs := by
  simp only [totalDiffEval, embed0Even_bHoch, prodAdd_zero, dIntEval]
  cases xs with
  | nil =>
    simp [embed0Even, embed0Odd, dsProd, d1Rec, d1_zero]
  | cons u us =>
    have hd1 : d1Rec (embed0Even (A := A) a).eval (u :: us) = (0, 0) := by
      have hgen : ∀ (ys : List (Abar A)) (F : List (Abar A) → A0 × A1),
          (∀ zs, zs ≠ [] → F zs = (0, 0)) → d1Rec F ys = (0, 0) := by
        intro ys
        induction ys with
        | nil => intro _ _; rfl
        | cons y ys' ih =>
          intro F hF
          simp only [d1Rec, hF (dsBar y :: ys') (by simp), zero_prodAdd]
          rw [ih (fun ts => F (y :: ts)) (fun ts _ => hF (y :: ts) (by simp)), prodSgn_zero]
      exact hgen (u :: us) (embed0Even (A := A) a).eval
        (fun zs hzs => by cases zs with | nil => exact absurd rfl hzs | cons _ _ => rfl)
    rw [hd1, prodSgn_zero, prodSub_zero]
    simp [embed0Even, embed0Odd, dsProd, d0_zero, d1_zero]

lemma embed0Odd_bHoch (b : A1) (xs : List (Abar A)) :
    bHochEval (q := false) (embed0Odd (A := A) b).eval xs = (0, 0) := by
  cases xs with
  | nil => rfl
  | cons u us =>
    cases us with
    | nil =>
      simp only [bHochEval, embed0Odd, d2Rec, prodSgn_zero, prodSub_zero, rightOuter,
        Bool.false_and, prodSgn_false]
      cases u with
      | inl x =>
        simp [abarVal, mProd, mul00_zero_left, mul00_zero_right, mul11_zero_left,
          mul11_zero_right, mul01_zero_right]
      | inr y =>
        simp [abarVal, mProd, mul00_zero_right, mul01_zero_left, A.mul11_anticomm y b]
    | cons v ws =>
      have htail : ∀ zs : List (Abar A), zs ≠ [] → (embed0Odd (A := A) b).eval zs = (0, 0) :=
        fun zs hzs => by cases zs with | nil => exact absurd rfl hzs | cons _ _ => rfl
      have hro := rightOuter_eq_zero_of_tail_zero (embed0Odd (A := A) b).eval htail u v ws
      have hd2 := d2Rec_eq_zero_of_tail_zero (embed0Odd (A := A) b).eval htail (u :: v :: ws)
      simp only [bHochEval, hro, hd2, prodSgn_zero, prodSub_zero]
      rw [htail (v :: ws) (by simp), mProd_zero_right, prodSgn_zero, zero_prodAdd]

lemma embed0Odd_totalDiff (b : A1) (xs : List (Abar A)) :
    totalDiffEval (q := false) (embed0Odd (A := A) b).eval xs =
      (embed0Even (A := A) (-(A.d1 b))).eval xs := by
  simp only [totalDiffEval, embed0Odd_bHoch, prodAdd_zero, dIntEval]
  cases xs with
  | nil =>
    simp [embed0Even, embed0Odd, dsProd, d1Rec, d0_zero]
  | cons u us =>
    have hd1 : d1Rec (embed0Odd (A := A) b).eval (u :: us) = (0, 0) := by
      have hgen : ∀ (ys : List (Abar A)) (F : List (Abar A) → A0 × A1),
          (∀ zs, zs ≠ [] → F zs = (0, 0)) → d1Rec F ys = (0, 0) := by
        intro ys
        induction ys with
        | nil => intro _ _; rfl
        | cons y ys' ih =>
          intro F hF
          simp only [d1Rec, hF (dsBar y :: ys') (by simp), zero_prodAdd]
          rw [ih (fun ts => F (y :: ts)) (fun ts _ => hF (y :: ts) (by simp)), prodSgn_zero]
      exact hgen (u :: us) (embed0Odd (A := A) b).eval
        (fun zs hzs => by cases zs with | nil => exact absurd rfl hzs | cons _ _ => rfl)
    rw [hd1, prodSgn_zero, prodSub_zero]
    simp [embed0Even, embed0Odd, dsProd, d0_zero, d1_zero]

end Part1Operators

section CochainOps

variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

lemma d1Rec_eval_add_slot {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v) :
    d1Rec F.eval (pre ++ abarAdd u v h :: suf) =
      prodAdd (d1Rec F.eval (pre ++ u :: suf)) (d1Rec F.eval (pre ++ v :: suf)) := by
  induction pre generalizing q F with
  | nil =>
    simp only [List.nil_append, d1Rec, sPar_abarAdd, dsBar_abarAdd]
    have hds := F.eval_add_slot [] suf (dsBar u) (dsBar v) (by simp [abarPar_dsBar, h])
    simp only [List.nil_append] at hds
    have hf : (fun ws => F.eval (abarAdd u v h :: ws)) =
        (fun ws => prodAdd (F.eval (u :: ws)) (F.eval (v :: ws))) := by
      funext ws
      exact F.eval_add_slot [] ws u v h
    have hsu : sPar u = sPar v := by cases u <;> cases v <;> cases h <;> rfl
    rw [hds, hf, d1Rec_add, prodSgn_prodAdd, hsu]
    rcases F.eval (dsBar u :: suf) with ⟨a0, a1⟩
    rcases F.eval (dsBar v :: suf) with ⟨b0, b1⟩
    rcases prodSgn (sPar v) (d1Rec (fun ws => F.eval (u :: ws)) suf) with ⟨c0, c1⟩
    rcases prodSgn (sPar v) (d1Rec (fun ws => F.eval (v :: ws)) suf) with ⟨d0, d1⟩
    simp only [prodAdd_mk, Prod.mk.injEq]; constructor <;> abel
  | cons w ws ih =>
    simp only [List.cons_append, d1Rec]
    have hs := F.eval_add_slot (dsBar w :: ws) suf u v h
    simp only [List.cons_append] at hs
    have hih := ih (shiftCochain w F)
    simp only [shiftCochain] at hih
    rw [hs, hih, prodSgn_prodAdd]
    rcases F.eval (dsBar w :: (ws ++ u :: suf)) with ⟨a0, a1⟩
    rcases F.eval (dsBar w :: (ws ++ v :: suf)) with ⟨b0, b1⟩
    rcases prodSgn (sPar w) (d1Rec (fun ws => F.eval (w :: ws)) (ws ++ u :: suf)) with ⟨c0, c1⟩
    rcases prodSgn (sPar w) (d1Rec (fun ws => F.eval (w :: ws)) (ws ++ v :: suf)) with ⟨d0, d1⟩
    simp only [prodAdd_mk, Prod.mk.injEq]; constructor <;> abel

lemma d1Rec_eval_smul_slot {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (r : R) (u : Abar A) :
    d1Rec F.eval (pre ++ abarSmul r u :: suf) =
      prodSmul A r (d1Rec F.eval (pre ++ u :: suf)) := by
  induction pre generalizing q F with
  | nil =>
    simp only [List.nil_append, d1Rec, sPar_abarSmul, dsBar_abarSmul]
    have h1 := F.eval_smul_slot [] suf r (dsBar u)
    simp only [List.nil_append] at h1
    rw [h1]
    have hf : (fun ws => F.eval (abarSmul r u :: ws)) =
        (fun ws => prodSmul A r (F.eval (u :: ws))) := by
      funext ws
      have := F.eval_smul_slot [] ws r u
      simpa using this
    have hd1_smul : ∀ (G : List (Abar A) → A0 × A1) (zs : List (Abar A)),
        d1Rec (fun ws => prodSmul A r (G ws)) zs = prodSmul A r (d1Rec G zs) := by
      intro G zs
      induction zs generalizing G with
      | nil => simp [d1Rec, prodSmul_zero_right]
      | cons z zs' ihz =>
        simp only [d1Rec]
        rw [ihz (fun ts => G (z :: ts)), ← prodSmul_sgn, ← prodSmul_add]
    rw [hf, hd1_smul, ← prodSmul_sgn, ← prodSmul_add]
  | cons w ws ih =>
    simp only [List.cons_append, d1Rec]
    have hs := F.eval_smul_slot (dsBar w :: ws) suf r u
    simp only [List.cons_append] at hs
    have hih := ih (shiftCochain w F)
    simp only [shiftCochain] at hih
    rw [hs, hih, ← prodSmul_sgn, ← prodSmul_add]

lemma d2Rec_eval_add_slot {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v) :
    d2Rec F.eval (pre ++ abarAdd u v h :: suf) =
      prodAdd (d2Rec F.eval (pre ++ u :: suf)) (d2Rec F.eval (pre ++ v :: suf)) := by
  induction pre generalizing q F with
  | nil =>
    cases suf with
    | nil => simp [d2Rec]
    | cons z zs =>
      simp only [List.nil_append, d2Rec, sPar_abarAdd, mBar_abarAdd_left]
      have h1 := F.eval_add_slot [] zs (mBar u z) (mBar v z) (by simp [abarPar_mBar, h])
      simp only [List.nil_append] at h1
      rw [h1]
      have hf : (fun ws => F.eval (abarAdd u v h :: ws)) =
          (fun ws => prodAdd (F.eval (u :: ws)) (F.eval (v :: ws))) := by
        funext ws; exact F.eval_add_slot [] ws u v h
      rw [hf, d2Rec_add, prodSgn_prodAdd]
      have hsu : sPar u = sPar v := by cases u <;> cases v <;> cases h <;> rfl
      rw [hsu]
      rcases F.eval (mBar u z :: zs) with ⟨a0, a1⟩
      rcases F.eval (mBar v z :: zs) with ⟨b0, b1⟩
      rcases prodSgn (sPar v) (d2Rec (fun ws => F.eval (u :: ws)) (z :: zs)) with ⟨c0, c1⟩
      rcases prodSgn (sPar v) (d2Rec (fun ws => F.eval (v :: ws)) (z :: zs)) with ⟨d0, d1⟩
      simp only [prodAdd_mk, Prod.mk.injEq]; constructor <;> abel
  | cons w ws ih =>
    cases ws with
    | nil =>
      simp only [List.cons_append, List.nil_append, d2Rec, mBar_abarAdd_right]
      have h1 := F.eval_add_slot [] suf (mBar w u) (mBar w v) (by simp [abarPar_mBar, h])
      simp only [List.nil_append] at h1
      have hih := ih (shiftCochain w F)
      simp only [List.nil_append, shiftCochain] at hih
      rw [h1, hih, prodSgn_prodAdd]
      rcases F.eval (mBar w u :: suf) with ⟨a0, a1⟩
      rcases F.eval (mBar w v :: suf) with ⟨b0, b1⟩
      rcases prodSgn (sPar w) (d2Rec (fun ws => F.eval (w :: ws)) (u :: suf)) with ⟨c0, c1⟩
      rcases prodSgn (sPar w) (d2Rec (fun ws => F.eval (w :: ws)) (v :: suf)) with ⟨d0, d1⟩
      simp only [prodAdd_mk, Prod.mk.injEq]; constructor <;> abel
    | cons z zs =>
      simp only [List.cons_append, d2Rec]
      have hs := F.eval_add_slot (mBar w z :: zs) suf u v h
      simp only [List.cons_append] at hs
      have hih := ih (shiftCochain w F)
      simp only [List.cons_append, shiftCochain] at hih
      rw [hs, hih, prodSgn_prodAdd]
      rcases F.eval (mBar w z :: (zs ++ u :: suf)) with ⟨a0, a1⟩
      rcases F.eval (mBar w z :: (zs ++ v :: suf)) with ⟨b0, b1⟩
      rcases prodSgn (sPar w) (d2Rec (fun ws => F.eval (w :: ws)) (z :: (zs ++ u :: suf))) with ⟨c0, c1⟩
      rcases prodSgn (sPar w) (d2Rec (fun ws => F.eval (w :: ws)) (z :: (zs ++ v :: suf))) with ⟨d0, d1⟩
      simp only [prodAdd_mk, Prod.mk.injEq]; constructor <;> abel

lemma d2Rec_eval_smul_slot {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (r : R) (u : Abar A) :
    d2Rec F.eval (pre ++ abarSmul r u :: suf) =
      prodSmul A r (d2Rec F.eval (pre ++ u :: suf)) := by
  induction pre generalizing q F with
  | nil =>
    cases suf with
    | nil => simp [d2Rec, prodSmul_zero_right]
    | cons z zs =>
      simp only [List.nil_append, d2Rec, sPar_abarSmul, mBar_abarSmul_left]
      have h1 := F.eval_smul_slot [] zs r (mBar u z)
      simp only [List.nil_append] at h1
      rw [h1]
      have hf : (fun ws => F.eval (abarSmul r u :: ws)) =
          (fun ws => prodSmul A r (F.eval (u :: ws))) := by
        funext ws
        have := F.eval_smul_slot [] ws r u
        simpa using this
      have hd2_smul : ∀ (G : List (Abar A) → A0 × A1) (zs' : List (Abar A)),
          d2Rec (fun ws => prodSmul A r (G ws)) zs' = prodSmul A r (d2Rec G zs') := by
        intro G zs'
        induction zs' generalizing G with
        | nil => simp [d2Rec, prodSmul_zero_right]
        | cons z1 zs1 ihz =>
          cases zs1 with
          | nil => simp [d2Rec, prodSmul_zero_right]
          | cons z2 zs2 =>
            simp only [d2Rec]
            rw [ihz (fun ts => G (z1 :: ts)), ← prodSmul_sgn, ← prodSmul_add]
      rw [hf, hd2_smul, ← prodSmul_sgn, ← prodSmul_add]
  | cons w ws ih =>
    cases ws with
    | nil =>
      simp only [List.cons_append, List.nil_append, d2Rec, mBar_abarSmul_right]
      have h1 := F.eval_smul_slot [] suf r (mBar w u)
      simp only [List.nil_append] at h1
      have hih := ih (shiftCochain w F)
      simp only [List.nil_append, shiftCochain] at hih
      rw [h1, hih, ← prodSmul_sgn, ← prodSmul_add]
    | cons z zs =>
      simp only [List.cons_append, d2Rec]
      have hs := F.eval_smul_slot (mBar w z :: zs) suf r u
      simp only [List.cons_append] at hs
      have hih := ih (shiftCochain w F)
      simp only [List.cons_append, shiftCochain] at hih
      rw [hs, hih, ← prodSmul_sgn, ← prodSmul_add]

lemma rightOuter_eval_add_slot {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v) :
    rightOuter F.eval (pre ++ abarAdd u v h :: suf) =
      prodAdd (rightOuter F.eval (pre ++ u :: suf)) (rightOuter F.eval (pre ++ v :: suf)) := by
  induction pre generalizing q F with
  | nil =>
    cases suf with
    | nil => simp [rightOuter, abarVal_abarAdd, mProd_add_right]
    | cons z zs =>
      have hf : (fun ws => F.eval (abarAdd u v h :: ws)) =
          (fun ws => prodAdd (F.eval (u :: ws)) (F.eval (v :: ws))) := by
        funext ws; exact F.eval_add_slot [] ws u v h
      simp only [List.nil_append, rightOuter, hf, rightOuter_add]
  | cons w ws ih =>
    cases ws with
    | nil => exact ih (shiftCochain w F)
    | cons z zs => exact ih (shiftCochain w F)

lemma rightOuter_eval_smul_slot {q : Bool} (F : HochCochain A q)
    (pre suf : List (Abar A)) (r : R) (u : Abar A) :
    rightOuter F.eval (pre ++ abarSmul r u :: suf) =
      prodSmul A r (rightOuter F.eval (pre ++ u :: suf)) := by
  induction pre generalizing q F with
  | nil =>
    cases suf with
    | nil => simp [rightOuter, abarVal_abarSmul, mProd_smul_right]
    | cons z zs =>
      have hf : (fun ws => F.eval (abarSmul r u :: ws)) =
          (fun ws => prodSmul A r (F.eval (u :: ws))) := by
        funext ws
        have := F.eval_smul_slot [] ws r u
        simpa using this
      have hro_smul : ∀ (G : List (Abar A) → A0 × A1) (zs' : List (Abar A)),
          rightOuter (fun ws => prodSmul A r (G ws)) zs' = prodSmul A r (rightOuter G zs') := by
        intro G zs'
        induction zs' generalizing G with
        | nil => simp [rightOuter, prodSmul_zero_right]
        | cons z1 zs1 ihz =>
          cases zs1 with
          | nil => simp [rightOuter, mProd_smul_left]
          | cons z2 zs2 => exact ihz (fun ts => G (z1 :: ts))
      simp only [List.nil_append, rightOuter, hf, hro_smul]
  | cons w ws ih =>
    cases ws with
    | nil => exact ih (shiftCochain w F)
    | cons z zs => exact ih (shiftCochain w F)

lemma d1Rec_eval_parity {q : Bool} (F : HochCochain A q) (xs : List (Abar A)) :
    IsHomog (!q ^^ listSPar xs) (d1Rec F.eval xs) := by
  induction xs generalizing q F with
  | nil => exact isHomog_zero _
  | cons u us ih =>
    simp only [d1Rec]
    refine isHomog_add ?_ ?_
    · have hp := F.eval_parity (dsBar u :: us)
      have hl : listSPar (dsBar u :: us) = !(listSPar (u :: us)) := by
        simp [listSPar, sPar_dsBar]
      rw [hl] at hp
      have hq : (q ^^ !(listSPar (u :: us))) = (!q ^^ listSPar (u :: us)) := by
        cases q <;> cases listSPar (u :: us) <;> rfl
      rwa [hq] at hp
    · refine isHomog_sgn (sPar u) ?_
      have h := ih (shiftCochain u F)
      have hq : (!(q ^^ sPar u) ^^ listSPar us) = (!q ^^ listSPar (u :: us)) := by
        simp only [listSPar]
        cases q <;> cases sPar u <;> cases listSPar us <;> rfl
      rwa [hq] at h

def dIntCochain {q : Bool} (F : HochCochain A q) : HochCochain A (!q) where
  eval := dIntEval (q := q) F.eval
  eval_parity xs := by
    refine isHomog_sub ?_ ?_
    · have h := isHomog_dsProd A (F.eval_parity xs)
      have hq : (!(q ^^ listSPar xs)) = (!q ^^ listSPar xs) := by
        cases q <;> cases listSPar xs <;> rfl
      rwa [hq] at h
    · exact isHomog_sgn q (d1Rec_eval_parity F xs)
  eval_add_slot pre suf u v h := by
    simp only [dIntEval, dsProd_add, F.eval_add_slot, d1Rec_eval_add_slot, prodSgn_prodAdd]
    rcases dsProd A (F.eval (pre ++ u :: suf)) with ⟨a0, a1⟩
    rcases dsProd A (F.eval (pre ++ v :: suf)) with ⟨b0, b1⟩
    rcases prodSgn q (d1Rec F.eval (pre ++ u :: suf)) with ⟨c0, c1⟩
    rcases prodSgn q (d1Rec F.eval (pre ++ v :: suf)) with ⟨d0, d1⟩
    simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel
  eval_smul_slot pre suf r u := by
    simp only [dIntEval, F.eval_smul_slot, dsProd_smul, d1Rec_eval_smul_slot, prodSmul_sgn,
      prodSmul_sub]

lemma d2Rec_eval_parity {q : Bool} (F : HochCochain A q) (xs : List (Abar A)) :
    IsHomog (!q ^^ listSPar xs) (d2Rec F.eval xs) := by
  induction xs generalizing q F with
  | nil => exact isHomog_zero _
  | cons u us ih =>
    cases us with
    | nil => exact isHomog_zero _
    | cons v ws =>
      simp only [d2Rec]
      refine isHomog_add ?_ ?_
      · have hp := F.eval_parity (mBar u v :: ws)
        have hl : listSPar (mBar u v :: ws) = !(listSPar (u :: v :: ws)) := by
          simp [listSPar, sPar_mBar]
        rw [hl] at hp
        have hq : (q ^^ !(listSPar (u :: v :: ws))) = (!q ^^ listSPar (u :: v :: ws)) := by
          cases q <;> cases listSPar (u :: v :: ws) <;> rfl
        rwa [hq] at hp
      · refine isHomog_sgn (sPar u) ?_
        have h := ih (shiftCochain u F)
        have hq : (!(q ^^ sPar u) ^^ listSPar (v :: ws)) = (!q ^^ listSPar (u :: v :: ws)) := by
          simp only [listSPar]
          cases q <;> cases sPar u <;> cases sPar v <;> cases listSPar ws <;> rfl
        rwa [hq] at h

lemma rightOuter_eval_parity {q : Bool} (F : HochCochain A q) (xs : List (Abar A)) :
    IsHomog (!q ^^ listSPar xs) (rightOuter F.eval xs) := by
  induction xs generalizing q F with
  | nil => exact isHomog_zero _
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [rightOuter]
      have h := isHomog_mProd A (isHomog_eval F []) (isHomog_abarVal A u)
      have hq : (!((q ^^ listSPar (A := A) []) ^^ sPar u)) = (!q ^^ listSPar [u]) := by
        simp only [listSPar]
        cases q <;> cases sPar u <;> rfl
      rwa [hq] at h
    | cons v ws =>
      have h := ih (shiftCochain u F)
      have hq : (!(q ^^ sPar u) ^^ listSPar (v :: ws)) = (!q ^^ listSPar (u :: v :: ws)) := by
        simp only [listSPar]
        cases q <;> cases sPar u <;> cases sPar v <;> cases listSPar ws <;> rfl
      rwa [hq] at h

def bHochCochain {q : Bool} (F : HochCochain A q) : HochCochain A (!q) where
  eval := bHochEval (q := q) F.eval
  eval_parity xs := by
    cases xs with
    | nil => exact isHomog_zero _
    | cons u us =>
      simp only [bHochEval]
      refine isHomog_sub (isHomog_add ?_ (rightOuter_eval_parity F (u :: us)))
        (isHomog_sgn q (d2Rec_eval_parity F (u :: us)))
      refine isHomog_sgn (q && sPar u) ?_
      have h := isHomog_mProd A (isHomog_abarVal A u) (isHomog_eval F us)
      have hq : (!(sPar u ^^ (q ^^ listSPar us))) = (!q ^^ listSPar (u :: us)) := by
        simp only [listSPar]
        cases q <;> cases sPar u <;> cases listSPar us <;> rfl
      rwa [hq] at h
  eval_add_slot pre suf u v h := by
    cases pre with
    | nil =>
      simp only [List.nil_append, bHochEval]
      have hsu : sPar u = sPar v := by cases u <;> cases v <;> cases h <;> rfl
      have h1 : prodSgn (q && sPar (abarAdd u v h)) (mProd A (abarVal (abarAdd u v h)) (F.eval suf)) =
          prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (F.eval suf)))
                  (prodSgn (q && sPar v) (mProd A (abarVal v) (F.eval suf))) := by
        rw [sPar_abarAdd, hsu, abarVal_abarAdd, mProd_add_left, prodSgn_prodAdd]
      have hro := rightOuter_eval_add_slot F [] suf u v h
      have hd2 := d2Rec_eval_add_slot F [] suf u v h
      simp only [List.nil_append] at hro hd2
      rw [h1, hro, hd2, prodSgn_prodAdd]
      rcases prodSgn (q && sPar u) (mProd A (abarVal u) (F.eval suf)) with ⟨a0, a1⟩
      rcases prodSgn (q && sPar v) (mProd A (abarVal v) (F.eval suf)) with ⟨b0, b1⟩
      rcases rightOuter F.eval (u :: suf) with ⟨c0, c1⟩
      rcases rightOuter F.eval (v :: suf) with ⟨d0, d1⟩
      rcases prodSgn q (d2Rec F.eval (u :: suf)) with ⟨e0, e1⟩
      rcases prodSgn q (d2Rec F.eval (v :: suf)) with ⟨f0, f1⟩
      simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel
    | cons w ws =>
      simp only [List.cons_append, bHochEval]
      rw [F.eval_add_slot ws suf u v h, mProd_add_right, prodSgn_prodAdd]
      have hro := rightOuter_eval_add_slot F (w :: ws) suf u v h
      have hd2 := d2Rec_eval_add_slot F (w :: ws) suf u v h
      simp only [List.cons_append] at hro hd2
      rw [hro, hd2, prodSgn_prodAdd]
      rcases prodSgn (q && sPar w) (mProd A (abarVal w) (F.eval (ws ++ u :: suf))) with ⟨a0, a1⟩
      rcases prodSgn (q && sPar w) (mProd A (abarVal w) (F.eval (ws ++ v :: suf))) with ⟨b0, b1⟩
      rcases rightOuter F.eval (w :: (ws ++ u :: suf)) with ⟨c0, c1⟩
      rcases rightOuter F.eval (w :: (ws ++ v :: suf)) with ⟨d0, d1⟩
      rcases prodSgn q (d2Rec F.eval (w :: (ws ++ u :: suf))) with ⟨e0, e1⟩
      rcases prodSgn q (d2Rec F.eval (w :: (ws ++ v :: suf))) with ⟨f0, f1⟩
      simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel
  eval_smul_slot pre suf r u := by
    cases pre with
    | nil =>
      simp only [List.nil_append, bHochEval, sPar_abarSmul, abarVal_abarSmul, mProd_smul_left,
        ← prodSmul_sgn]
      have hro := rightOuter_eval_smul_slot F [] suf r u
      have hd2 := d2Rec_eval_smul_slot F [] suf r u
      simp only [List.nil_append] at hro hd2
      rw [hro, hd2, ← prodSmul_sgn, ← prodSmul_add, ← prodSmul_sub]
    | cons w ws =>
      simp only [List.cons_append, bHochEval]
      rw [F.eval_smul_slot ws suf r u, mProd_smul_right, ← prodSmul_sgn]
      have hro := rightOuter_eval_smul_slot F (w :: ws) suf r u
      have hd2 := d2Rec_eval_smul_slot F (w :: ws) suf r u
      simp only [List.cons_append] at hro hd2
      rw [hro, hd2, ← prodSmul_sgn, ← prodSmul_add, ← prodSmul_sub]

def subCochain {q : Bool} (F G : HochCochain A q) : HochCochain A q where
  eval xs := prodSub (F.eval xs) (G.eval xs)
  eval_parity xs := isHomog_sub (F.eval_parity xs) (G.eval_parity xs)
  eval_add_slot pre suf u v h := by
    rw [F.eval_add_slot, G.eval_add_slot]
    rcases F.eval (pre ++ u :: suf) with ⟨a0, a1⟩
    rcases F.eval (pre ++ v :: suf) with ⟨b0, b1⟩
    rcases G.eval (pre ++ u :: suf) with ⟨c0, c1⟩
    rcases G.eval (pre ++ v :: suf) with ⟨d0, d1⟩
    simp only [prodAdd_mk, prodSub_mk]; refine Prod.ext ?_ ?_ <;> abel
  eval_smul_slot pre suf r u := by
    rw [F.eval_smul_slot, G.eval_smul_slot, prodSmul_sub]

def restrictLen (n : Nat) {q : Bool} (F : HochCochain A q) : HochCochain A q where
  eval xs := if xs.length = n then F.eval xs else (0, 0)
  eval_parity xs := by
    by_cases h : xs.length = n
    · rw [if_pos h]; exact F.eval_parity xs
    · rw [if_neg h]; exact isHomog_zero _
  eval_add_slot pre suf u v hv := by
    have hl1 : (pre ++ abarAdd u v hv :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    have hl2 : (pre ++ v :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    by_cases h : (pre ++ u :: suf).length = n
    · rw [if_pos (hl1.trans h), if_pos h, if_pos (hl2.trans h), F.eval_add_slot]
    · rw [if_neg (fun h' => h (hl1.symm.trans h')), if_neg h,
        if_neg (fun h' => h (hl2.symm.trans h')), prodAdd_zero]
  eval_smul_slot pre suf r u := by
    have hl : (pre ++ abarSmul r u :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    by_cases h : (pre ++ u :: suf).length = n
    · rw [if_pos (hl.trans h), if_pos h, F.eval_smul_slot]
    · rw [if_neg (fun h' => h (hl.symm.trans h')), if_neg h, prodSmul_zero_right]

def castCochain {q1 q2 : Bool} (h : q1 = q2) (F : HochCochain A q1) : HochCochain A q2 where
  eval := F.eval
  eval_parity xs := by subst h; exact F.eval_parity xs
  eval_add_slot := F.eval_add_slot
  eval_smul_slot := F.eval_smul_slot

end CochainOps

section Part2Poly

section NatSum

lemma natSum_add {R : Type} [CommRing R] (f g : Nat → R) (n : Nat) :
    natSum (fun i => f i + g i) n = natSum f n + natSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih]
    ring

lemma natSum_zero {R : Type} [CommRing R] (f : Nat → R) (n : Nat)
    (h : ∀ i : Nat, i ≤ n → f i = 0) : natSum f n = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [natSum, ih (fun i hi => h i (Nat.le_succ_of_le hi)),
      h (n + 1) (Nat.le_refl _), add_zero]

lemma natSum_mul_left {R : Type} [CommRing R] (c : R) (f : Nat → R) (n : Nat) :
    natSum (fun i => c * f i) n = c * natSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih, mul_add]

lemma natSum_mul_right {R : Type} [CommRing R] (f : Nat → R) (c : R) (n : Nat) :
    natSum (fun i => f i * c) n = natSum f n * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih, add_mul]

lemma natSum_shift {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    natSum f (n + 1) = f 0 + natSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natSum f (n + 1) + f (n + 2) = f 0 + (natSum (fun i => f (i + 1)) n + f (n + 2))
    rw [ih, add_assoc]

lemma natSum_congr {R : Type} [CommRing R] (f g : Nat → R) (n : Nat)
    (h : ∀ i : Nat, i ≤ n → f i = g i) : natSum f n = natSum g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [natSum, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

lemma natSum_rev {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    natSum (fun i => f (n - i)) n = natSum f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 : natSum (fun i => f (n + 1 - i)) (n + 1) =
        natSum (fun i => f (n + 1 - i)) n + f 0 := by
      simp [natSum]
    have h2 : natSum (fun i => f (n + 1 - i)) n = natSum (fun i => f (n - i + 1)) n := by
      refine natSum_congr _ _ n (fun i hi => ?_)
      have : n + 1 - i = n - i + 1 := by omega
      rw [this]
    rw [h1, h2, ih (fun i => f (i + 1)), natSum_shift, add_comm]

lemma natSum_swap {R : Type} [CommRing R] (F : Nat → Nat → R) (n : Nat) :
    natSum (fun k => natSum (fun i => F i k) k) n =
      natSum (fun i => natSum (fun j => F i (i + j)) (n - i)) n := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    have hl : natSum (fun k => natSum (fun i => F i k) k) (n + 1) =
        natSum (fun k => natSum (fun i => F i k) k) n +
          (natSum (fun i => F i (n + 1)) n + F (n + 1) (n + 1)) := rfl
    rw [hl, ih]
    have hc : natSum (fun i => natSum (fun j => F i (i + j)) (n - i)) n +
          natSum (fun i => F i (n + 1)) n =
        natSum (fun i => natSum (fun j => F i (i + j)) (n + 1 - i)) n := by
      rw [← natSum_add]
      refine natSum_congr _ _ n (fun i hi => ?_)
      have hs : n + 1 - i = (n - i) + 1 := by omega
      have ha : i + (n - i + 1) = n + 1 := by omega
      rw [hs, natSum, ha]
    have hr : natSum (fun i => natSum (fun j => F i (i + j)) (n + 1 - i)) (n + 1) =
        natSum (fun i => natSum (fun j => F i (i + j)) (n + 1 - i)) n + F (n + 1) (n + 1) := by
      simp [natSum]
    rw [← add_assoc, hc, hr]

end NatSum

section PolyProps

lemma poly_ext {R : Type} [CommRing R] {p q : Poly R}
    (h : ∀ n : Nat, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q
  simp only [Poly.mk.injEq]
  funext n; exact h n

@[simp] lemma polyConst_coeff_zero {R : Type} [CommRing R] (r : R) :
    (polyConst r).coeff 0 = r := rfl

@[simp] lemma polyConst_coeff_succ {R : Type} [CommRing R] (r : R) (n : Nat) :
    (polyConst r).coeff (n + 1) = 0 := rfl

@[simp] lemma poly_zero_coeff {R : Type} [CommRing R] (n : Nat) :
    (0 : Poly R).coeff n = 0 := by
  cases n <;> rfl

@[simp] lemma poly_add_coeff {R : Type} [CommRing R] (p q : Poly R) (n : Nat) :
    (p + q).coeff n = p.coeff n + q.coeff n := rfl

@[simp] lemma poly_neg_coeff {R : Type} [CommRing R] (p : Poly R) (n : Nat) :
    (-p).coeff n = -(p.coeff n) := rfl

@[simp] lemma poly_sub_coeff {R : Type} [CommRing R] (p q : Poly R) (n : Nat) :
    (p - q).coeff n = p.coeff n - q.coeff n := by
  rw [sub_eq_add_neg, poly_add_coeff, poly_neg_coeff, ← sub_eq_add_neg]

def polySmul {R : Type} [CommRing R] (r : R) (p : Poly R) : Poly R where
  coeff n := r * p.coeff n
  fin_supp :=
    let ⟨N, hN⟩ := p.fin_supp
    ⟨N, fun k hk => by rw [hN k hk, mul_zero]⟩

lemma polyMul_comm {R : Type} [CommRing R] (p q : Poly R) : polyMul p q = polyMul q p := by
  refine poly_ext (fun n => ?_)
  simp only [polyMul]
  rw [← natSum_rev (fun i => p.coeff i * q.coeff (n - i)) n]
  refine natSum_congr _ _ n (fun i hi => ?_)
  have hs : n - (n - i) = i := by omega
  rw [hs, mul_comm]

lemma polyMul_assoc {R : Type} [CommRing R] (p q r : Poly R) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  refine poly_ext (fun n => ?_)
  simp only [polyMul]
  have h1 : natSum (fun k => natSum (fun i => p.coeff i * q.coeff (k - i)) k * r.coeff (n - k)) n =
      natSum (fun k => natSum (fun i => p.coeff i * q.coeff (k - i) * r.coeff (n - k)) k) n := by
    refine natSum_congr _ _ n (fun k _ => ?_)
    exact (natSum_mul_right _ _ k).symm
  have h2 : natSum (fun i => p.coeff i * natSum (fun j => q.coeff j * r.coeff (n - i - j)) (n - i)) n =
      natSum (fun i => natSum (fun j => p.coeff i * (q.coeff j * r.coeff (n - i - j))) (n - i)) n := by
    refine natSum_congr _ _ n (fun i _ => ?_)
    exact (natSum_mul_left _ _ (n - i)).symm
  rw [h1, h2, natSum_swap]
  refine natSum_congr _ _ n (fun i hi => ?_)
  refine natSum_congr _ _ (n - i) (fun j hj => ?_)
  have hs1 : i + j - i = j := by omega
  have hs2 : n - (i + j) = n - i - j := by omega
  rw [hs1, hs2, mul_assoc]

lemma polyConst_one_mul {R : Type} [CommRing R] (p : Poly R) :
    polyMul (polyConst 1) p = p := by
  refine poly_ext (fun n => ?_)
  simp only [polyMul]
  cases n with
  | zero => simp [natSum]
  | succ m =>
    rw [natSum_shift]
    have hz : natSum (fun i => (0 : R)) m = 0 := natSum_zero _ m (fun _ _ => rfl)
    simp [hz]

lemma polyMul_add_left {R : Type} [CommRing R] (p q r : Poly R) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  refine poly_ext (fun n => ?_)
  simp only [polyMul, polyAdd, ← natSum_add]
  refine natSum_congr _ _ n (fun i _ => add_mul _ _ _)

lemma polyMul_smul_left {R : Type} [CommRing R] (c : R) (p q : Poly R) :
    polyMul (polySmul c p) q = polySmul c (polyMul p q) := by
  refine poly_ext (fun n => ?_)
  simp only [polyMul, polySmul, ← natSum_mul_left]
  refine natSum_congr _ _ n (fun i _ => mul_assoc _ _ _)

lemma polyDeriv_add {R : Type} [CommRing R] (p q : Poly R) :
    polyDeriv (polyAdd p q) = polyAdd (polyDeriv p) (polyDeriv q) := by
  refine poly_ext (fun n => ?_)
  simp [polyDeriv, polyAdd, mul_add]

lemma polyDeriv_smul {R : Type} [CommRing R] (c : R) (p : Poly R) :
    polyDeriv (polySmul c p) = polySmul c (polyDeriv p) := by
  refine poly_ext (fun n => ?_)
  simp only [polyDeriv, polySmul]
  ring

lemma polyDeriv_polyMul {R : Type} [CommRing R] (p q : Poly R) :
    polyDeriv (polyMul p q) = polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q)) := by
  refine poly_ext (fun n => ?_)
  simp only [polyDeriv, polyMul, polyAdd]
  rw [← natSum_mul_left]
  have hsplit : natSum (fun i => ((n + 1 : Nat) : R) * (p.coeff i * q.coeff (n + 1 - i))) (n + 1) =
      natSum (fun i => ((i : Nat) : R) * p.coeff i * q.coeff (n + 1 - i) +
        p.coeff i * (((n + 1 - i : Nat) : R) * q.coeff (n + 1 - i))) (n + 1) := by
    refine natSum_congr _ _ (n + 1) (fun i hi => ?_)
    have hn : ((n + 1 : Nat) : R) = (i : R) + ((n + 1 - i : Nat) : R) := by
      have : n + 1 = i + (n + 1 - i) := by omega
      conv_lhs => rw [this]
      rw [Nat.cast_add]
    rw [hn]; ring
  rw [hsplit, natSum_add]
  have ht1 : natSum (fun i => ((i : Nat) : R) * p.coeff i * q.coeff (n + 1 - i)) (n + 1) =
      natSum (fun i => ((i + 1 : Nat) : R) * p.coeff (i + 1) * q.coeff (n - i)) n := by
    rw [natSum_shift]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine natSum_congr _ _ n (fun i _ => ?_)
    have hs : n + 1 - (i + 1) = n - i := by omega
    rw [hs]
  have ht2 : natSum (fun i => p.coeff i * (((n + 1 - i : Nat) : R) * q.coeff (n + 1 - i))) (n + 1) =
      natSum (fun i => p.coeff i * (((n - i + 1 : Nat) : R) * q.coeff (n - i + 1))) n := by
    simp only [natSum, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine natSum_congr _ _ n (fun i hi => ?_)
    have hs : n + 1 - i = n - i + 1 := by omega
    rw [hs]
  rw [ht1, ht2]

def deRhamA1 (R : Type) [CommRing R] : AugSuperDGA R (Poly R) (Poly R) where
  smul0 := polySmul
  smul1 := polySmul
  smul0_zero x := poly_ext (fun n => by simp [polySmul])
  smul0_one x := poly_ext (fun n => one_mul _)
  smul0_add r x y := poly_ext (fun n => mul_add _ _ _)
  smul0_add_left r s x := poly_ext (fun n => add_mul _ _ _)
  smul0_mul r s x := poly_ext (fun n => mul_assoc _ _ _)
  smul1_zero y := poly_ext (fun n => by simp [polySmul])
  smul1_one y := poly_ext (fun n => one_mul _)
  smul1_add r x y := poly_ext (fun n => mul_add _ _ _)
  smul1_add_left r s y := poly_ext (fun n => add_mul _ _ _)
  smul1_mul r s y := poly_ext (fun n => mul_assoc _ _ _)
  one := polyConst 1
  mul00 := polyMul
  mul01 := polyMul
  mul11 _ _ := polyConst 0
  mul00_comm := polyMul_comm
  mul11_anticomm _ _ := poly_ext (fun n => by cases n <;> simp)
  mul00_assoc := polyMul_assoc
  mul001_assoc := polyMul_assoc
  mul011_assoc x y z := by
    rw [polyMul_comm]
    refine poly_ext (fun n => ?_)
    have hz : (polyMul (polyConst (0 : R)) x).coeff n = 0 := by
      simp only [polyMul]
      exact natSum_zero _ n (fun i _ => by cases i <;> simp)
    rw [hz]; cases n <;> rfl
  mul111_assoc x y z := by
    refine poly_ext (fun n => ?_)
    simp only [polyMul]
    rw [natSum_zero _ n (fun i _ => by cases i <;> simp),
        natSum_zero _ n (fun i _ => by cases i <;> simp)]
  one_mul00 := polyConst_one_mul
  one_mul01 := polyConst_one_mul
  mul00_add_left x y z := polyMul_add_left x y z
  mul01_add_left x y z := polyMul_add_left x y z
  mul01_add_right x y z := by
    change polyMul x (polyAdd y z) = polyAdd (polyMul x y) (polyMul x z)
    rw [polyMul_comm, polyMul_add_left, polyMul_comm y x, polyMul_comm z x]
  mul11_add_left _ _ _ := poly_ext (fun n => by cases n <;> simp)
  mul00_smul_left := polyMul_smul_left
  mul01_smul_left := polyMul_smul_left
  mul01_smul_right r x y := by
    rw [polyMul_comm, polyMul_smul_left, polyMul_comm]
  mul11_smul_left r _ _ := poly_ext (fun n => by cases n <;> simp [polySmul])
  d0 := polyDeriv
  d1 _ := polyConst 0
  d0_add x y := polyDeriv_add x y
  d0_smul := polyDeriv_smul
  d1_add _ _ := poly_ext (fun n => by cases n <;> simp)
  d1_smul r _ := poly_ext (fun n => by cases n <;> simp [polySmul])
  d1_d0 _ := rfl
  d0_d1 _ := poly_ext (fun n => by simp [polyDeriv])
  d0_mul00 x y := by
    change polyDeriv (polyMul x y) = polyAdd (polyMul y (polyDeriv x)) (polyMul x (polyDeriv y))
    rw [polyDeriv_polyMul, polyMul_comm y (polyDeriv x)]
  d1_mul01 x y := by
    refine poly_ext (fun n => ?_)
    change (polyConst (0 : R)).coeff n = (polyAdd (polyConst 0) (polyMul x (polyConst 0))).coeff n
    simp only [polyAdd, polyMul]
    rw [natSum_zero _ n (fun i _ => by cases n - i <;> simp)]
    cases n <;> simp
  d0_mul11 x y := by
    refine poly_ext (fun n => ?_)
    have hz : ∀ p : Poly R, polyMul (polyConst (0 : R)) p = polyConst 0 := fun p =>
      poly_ext (fun k => by
        simp only [polyMul]
        rw [natSum_zero _ k (fun i _ => by cases i <;> simp)]
        cases k <;> rfl)
    rw [hz, hz]
    change (polyDeriv (polyConst 0)).coeff n = (polyConst (0 : R) - polyConst 0).coeff n
    simp [polyDeriv]
  eps f := f.coeff 0
  eps_one := rfl
  eps_add _ _ := rfl
  eps_smul _ _ := rfl
  eps_mul x y := by simp [polyMul, natSum]
  eps_mul11 _ _ := rfl
  eps_d1 _ := rfl

lemma isDeRhamA1_deRhamA1 (R : Type) [CommRing R] : IsDeRhamA1 (deRhamA1 R) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

def polyInt {R : Type} [CommRing R] (invNat : Nat → R) (ω : Poly R) : Poly R where
  coeff
    | 0 => 0
    | n + 1 => invNat n * ω.coeff n
  fin_supp :=
    let ⟨N, hN⟩ := ω.fin_supp
    ⟨N + 1, fun k hk => by
      cases k with
      | zero => exact absurd hk (by omega)
      | succ m =>
        have hm : N ≤ m := by omega
        dsimp
        rw [hN m hm, mul_zero]⟩

lemma polyDeriv_polyInt {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (ω : Poly R) :
    polyDeriv (polyInt invNat ω) = ω := by
  refine poly_ext (fun n => ?_)
  simp only [polyDeriv, polyInt]
  rw [← mul_assoc, hinv n, one_mul]

lemma polyInt_polyDeriv {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (f : Poly R) :
    polyInt invNat (polyDeriv f) = f - polyConst (f.coeff 0) := by
  refine poly_ext (fun n => ?_)
  change (polyInt invNat (polyDeriv f)).coeff n = (polyAdd f (polyNeg (polyConst (f.coeff 0)))).coeff n
  cases n with
  | zero => simp [polyInt, polyAdd, polyNeg, polyConst]
  | succ m =>
    simp only [polyInt, polyDeriv, polyAdd, polyNeg, polyConst, add_zero, neg_zero]
    rw [← mul_assoc, mul_comm (invNat m), hinv m, one_mul]

lemma polyInt_add {R : Type} [CommRing R] (invNat : Nat → R) (x y : Poly R) :
    polyInt invNat (x + y) = polyInt invNat x + polyInt invNat y := by
  refine poly_ext (fun n => ?_)
  cases n with
  | zero =>
    change (0 : R) = (0 : R) + 0
    rw [add_zero]
  | succ m =>
    change invNat m * (x.coeff m + y.coeff m) = invNat m * x.coeff m + invNat m * y.coeff m
    exact mul_add _ _ _

lemma polyInt_neg {R : Type} [CommRing R] (invNat : Nat → R) (x : Poly R) :
    polyInt invNat (-x) = -(polyInt invNat x) := by
  refine poly_ext (fun n => ?_)
  cases n with
  | zero => change (0 : R) = -0; rw [neg_zero]
  | succ m => change invNat m * (-(x.coeff m)) = -(invNat m * x.coeff m); exact mul_neg _ _

lemma polyInt_smul {R : Type} [CommRing R] (invNat : Nat → R) (r : R) (x : Poly R) :
    polyInt invNat (polySmul r x) = polySmul r (polyInt invNat x) := by
  refine poly_ext (fun n => ?_)
  cases n with
  | zero => change (0 : R) = r * 0; rw [mul_zero]
  | succ m => change invNat m * (r * x.coeff m) = r * (invNat m * x.coeff m); ring

lemma polySmul_neg {R : Type} [CommRing R] (r : R) (p : Poly R) :
    -(polySmul r p) = polySmul r (-p) :=
  poly_ext (fun n => by simp [polySmul, mul_neg])

lemma polyInt_eps_zero {R : Type} [CommRing R] (invNat : Nat → R) (y : Poly R) :
    (deRhamA1 R).eps (-(polyInt invNat y)) = 0 := by
  simp [deRhamA1, polyInt]

def homotopyK {R : Type} [CommRing R] (invNat : Nat → R)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) :
    HochCochain (deRhamA1 R) (!q) where
  eval
    | [] => (0, 0)
    | Sum.inl _ :: _ => (0, 0)
    | Sum.inr y :: us =>
        prodSgn q (F.eval (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩ :: us))
  eval_parity xs := by
    cases xs with
    | nil => exact isHomog_zero _
    | cons u us =>
      cases u with
      | inl x => exact isHomog_zero _
      | inr y =>
        refine isHomog_sgn q ?_
        have hp := F.eval_parity (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩ :: us)
        have hq : (q ^^ listSPar (A := deRhamA1 R) (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩ :: us)) =
            (!q ^^ listSPar (A := deRhamA1 R) (Sum.inr y :: us)) := by
          simp only [listSPar, sPar, abarPar, Bool.not_false, Bool.not_true]
          cases q <;> cases listSPar us <;> rfl
        rwa [hq] at hp
  eval_add_slot pre suf u v h := by
    cases pre with
    | nil =>
      cases u with
      | inl x =>
        cases v with
        | inl y => simp [abarAdd]
        | inr _ => exact Bool.noConfusion h
      | inr x =>
        cases v with
        | inl _ => exact Bool.noConfusion h
        | inr y =>
          have hadd : (Sum.inl ⟨-(polyInt invNat (x + y)), polyInt_eps_zero invNat (x + y)⟩ : Abar (deRhamA1 R)) =
              abarAdd (Sum.inl ⟨-(polyInt invNat x), polyInt_eps_zero invNat x⟩)
                      (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩) rfl := by
            apply congrArg Sum.inl; apply Subtype.ext
            change -(polyInt invNat (x + y)) = -(polyInt invNat x) + -(polyInt invNat y)
            rw [polyInt_add, neg_add]
          dsimp only [List.nil_append, abarAdd]
          rw [hadd]
          have hf := F.eval_add_slot [] suf
            (Sum.inl ⟨-(polyInt invNat x), polyInt_eps_zero invNat x⟩)
            (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩) rfl
          simp only [List.nil_append] at hf
          rw [hf, prodSgn_prodAdd]
    | cons w ws =>
      cases w with
      | inl x => simp
      | inr y =>
        simp only [List.cons_append]
        have hf := F.eval_add_slot (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩ :: ws) suf u v h
        simp only [List.cons_append] at hf
        rw [hf, prodSgn_prodAdd]
  eval_smul_slot pre suf r u := by
    cases pre with
    | nil =>
      cases u with
      | inl x => simp [abarSmul, prodSmul_zero_right]
      | inr y =>
        simp only [List.nil_append, abarSmul]
        have hs : (Sum.inl ⟨-(polyInt invNat ((deRhamA1 R).smul1 r y)), polyInt_eps_zero invNat _⟩ : Abar (deRhamA1 R)) =
            abarSmul r (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩) := by
          apply congrArg Sum.inl; apply Subtype.ext
          change -(polyInt invNat (polySmul r y)) = polySmul r (-(polyInt invNat y))
          rw [polyInt_smul, polySmul_neg]
        rw [hs]
        have hf := F.eval_smul_slot [] suf r
          (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩)
        simp only [List.nil_append] at hf
        rw [hf, ← prodSmul_sgn]
    | cons w ws =>
      cases w with
      | inl x => simp [prodSmul_zero_right]
      | inr y =>
        simp only [List.cons_append]
        have hf := F.eval_smul_slot (Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩ :: ws) suf r u
        simp only [List.cons_append] at hf
        rw [hf, ← prodSmul_sgn]

lemma homotopyK_eq {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) (u : Abar (deRhamA1 R)) (us : List (Abar (deRhamA1 R))) :
    prodAdd (dIntEval (q := !q) (homotopyK invNat F).eval (u :: us))
            ((homotopyK invNat (dIntCochain F)).eval (u :: us)) = F.eval (u :: us) := by
  cases u with
  | inl x =>
    have hK0 : (homotopyK invNat F).eval (Sum.inl x :: us) = (0, 0) := rfl
    have hK0' : (homotopyK invNat (dIntCochain F)).eval (Sum.inl x :: us) = (0, 0) := rfl
    have hds0 : dsProd (deRhamA1 R) (0, 0) = (0, 0) := by simp [dsProd, d0_zero, d1_zero]
    have hd1_tail : d1Rec (fun ws => (homotopyK invNat F).eval (Sum.inl x :: ws)) us = (0, 0) := by
      have hgen : ∀ (zs : List (Abar (deRhamA1 R))) (G : List (Abar (deRhamA1 R)) → Poly R × Poly R),
          (∀ ws, G ws = (0, 0)) → d1Rec G zs = (0, 0) := by
        intro zs
        induction zs with
        | nil => intro _ _; rfl
        | cons z zs' ihz =>
          intro G hG
          simp only [d1Rec, hG, zero_prodAdd]
          rw [ihz (fun _ => (0, 0)) (fun _ => rfl), prodSgn_zero]
      exact hgen us _ (fun _ => rfl)
    have hsub : (Sum.inl ⟨-(polyInt invNat (-((deRhamA1 R).d0 x.1))), polyInt_eps_zero invNat _⟩ : Abar (deRhamA1 R)) =
        Sum.inl x := by
      apply congrArg Sum.inl; apply Subtype.ext
      change -(polyInt invNat (-(polyDeriv x.1))) = x.1
      rw [polyInt_neg, neg_neg, polyInt_polyDeriv invNat hinv]
      have hx0 : x.1.coeff 0 = 0 := x.2
      rw [hx0]
      have hpc0 : polyConst (0 : R) = 0 := rfl
      rw [hpc0, sub_zero]
    simp only [dIntEval, d1Rec, hK0, hK0', hds0, hd1_tail, prodSgn_zero, prodAdd_zero]
    dsimp only [dsBar, homotopyK]
    rw [hsub, prodSgn_prodSgn]
    have hnq : (!q ^^ q) = true := by cases q <;> rfl
    rw [hnq, prodSgn_true, zero_prodSub, prodNeg_neg]
  | inr y =>
    let u' : Abar (deRhamA1 R) := Sum.inl ⟨-(polyInt invNat y), polyInt_eps_zero invNat y⟩
    have hds_u : dsBar u' = Sum.inr y := by
      simp only [dsBar, u']
      apply congrArg Sum.inr
      change -((deRhamA1 R).d0 (-(polyInt invNat y))) = y
      rw [d0_neg (deRhamA1 R), neg_neg]
      exact polyDeriv_polyInt invNat hinv y
    have hds_y : dsBar (Sum.inr y : Abar (deRhamA1 R)) = Sum.inl ⟨0, eps_zero (deRhamA1 R)⟩ := by
      apply congrArg Sum.inl; apply Subtype.ext; simp [deRhamA1]; rfl
    have hK_ds : (homotopyK invNat F).eval (dsBar (Sum.inr y) :: us) = (0, 0) := by
      rw [hds_y]; rfl
    have hK_tail : d1Rec (fun ws => (homotopyK invNat F).eval (Sum.inr y :: ws)) us =
        prodSgn q (d1Rec (fun ws => F.eval (u' :: ws)) us) := by
      have hfun : (fun ws => (homotopyK invNat F).eval (Sum.inr y :: ws)) =
          (fun ws => prodSgn q (F.eval (u' :: ws))) := by
        funext ws; rfl
      rw [hfun, d1Rec_sgn]
    have hLHS1 : dIntEval (q := !q) (homotopyK invNat F).eval (Sum.inr y :: us) =
        prodSub (prodSgn q (dsProd (deRhamA1 R) (F.eval (u' :: us))))
                (prodSgn (!q) (prodSgn q (d1Rec (fun ws => F.eval (u' :: ws)) us))) := by
      simp only [dIntEval, d1Rec]
      change prodSub (dsProd (deRhamA1 R) (prodSgn q (F.eval (u' :: us))))
        (prodSgn (!q) (prodAdd ((homotopyK invNat F).eval (dsBar (Sum.inr y) :: us))
          (prodSgn (sPar (Sum.inr y)) (d1Rec (fun ws => (homotopyK invNat F).eval (Sum.inr y :: ws)) us)))) = _
      rw [dsProd_sgn, hK_ds, hK_tail, zero_prodAdd]
      have hsp : sPar (Sum.inr y : Abar (deRhamA1 R)) = false := rfl
      rw [hsp, prodSgn_false]
    have hLHS2 : (homotopyK invNat (dIntCochain F)).eval (Sum.inr y :: us) =
        prodSgn (!q) (prodSub (dsProd (deRhamA1 R) (F.eval (u' :: us)))
          (prodSgn q (prodAdd (F.eval (Sum.inr y :: us))
            (prodNeg (d1Rec (fun ws => F.eval (u' :: ws)) us))))) := by
      simp only [homotopyK, dIntCochain, dIntEval, d1Rec]
      rw [hds_u]
      have hsp : sPar u' = true := rfl
      rw [hsp, prodSgn_true]
    have hnq : (!q ^^ q) = true := by cases q <;> rfl
    rw [hLHS1, hLHS2]
    simp only [prodSgn_prodSub, prodSgn_prodSgn, prodSgn_prodAdd, prodSgn_prodNeg, hnq, prodSgn_true]
    set D := dsProd (deRhamA1 R) (F.eval (u' :: us))
    set R1 := d1Rec (fun ws => F.eval (u' :: ws)) us
    set V := F.eval (Sum.inr y :: us)
    have hD : prodAdd (prodSgn q D) (prodSgn (!q) D) = (0, 0) := prodAdd_prodSgn_not q D
    have hD1 : (prodSgn q D).1 + (prodSgn (!q) D).1 = 0 := congrArg Prod.fst hD
    have hD2 : (prodSgn q D).2 + (prodSgn (!q) D).2 = 0 := congrArg Prod.snd hD
    refine Prod.ext ?_ ?_
    · change ((prodSgn q D).1 - -R1.1) + ((prodSgn (!q) D).1 - (-V.1 + - -R1.1)) = V.1
      calc ((prodSgn q D).1 - -R1.1) + ((prodSgn (!q) D).1 - (-V.1 + - -R1.1))
          = ((prodSgn q D).1 + (prodSgn (!q) D).1) + V.1 := by abel
        _ = 0 + V.1 := by rw [hD1]
        _ = V.1 := zero_add V.1
    · change ((prodSgn q D).2 - -R1.2) + ((prodSgn (!q) D).2 - (-V.2 + - -R1.2)) = V.2
      calc ((prodSgn q D).2 - -R1.2) + ((prodSgn (!q) D).2 - (-V.2 + - -R1.2))
          = ((prodSgn q D).2 + (prodSgn (!q) D).2) + V.2 := by abel
        _ = 0 + V.2 := by rw [hD2]
        _ = V.2 := zero_add V.2

def gUpto {R : Type} [CommRing R] (invNat : Nat → R)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) (g0 : Poly R × Poly R) (hg0 : IsHomog (!q) g0) :
    Nat → HochCochain (deRhamA1 R) (!q)
  | 0 =>
      { eval := fun xs => match xs with | [] => g0 | _ :: _ => (0, 0)
        eval_parity := fun xs => by
          cases xs with
          | nil => cases q <;> exact hg0
          | cons _ _ => exact isHomog_zero _
        eval_add_slot := fun pre suf u v _ => by
          cases pre <;> simp
        eval_smul_slot := fun pre suf r u => by
          cases pre <;> simp [prodSmul_zero_right] }
  | n + 1 =>
      let prev := gUpto invNat F g0 hg0 n
      let rem := restrictLen (n + 1) (subCochain F (castCochain (Bool.not_not q) (bHochCochain prev)))
      let corr := homotopyK invNat rem
      { eval := fun xs => if xs.length = n + 1 then corr.eval xs else prev.eval xs
        eval_parity := fun xs => by
          by_cases h : xs.length = n + 1
          · rw [if_pos h]; exact corr.eval_parity xs
          · rw [if_neg h]; exact prev.eval_parity xs
        eval_add_slot := fun pre suf u v hv => by
          have hl1 : (pre ++ abarAdd u v hv :: suf).length = (pre ++ u :: suf).length := by
            simp [List.length_append]
          have hl2 : (pre ++ v :: suf).length = (pre ++ u :: suf).length := by
            simp [List.length_append]
          by_cases h : (pre ++ u :: suf).length = n + 1
          · rw [if_pos (hl1.trans h), if_pos h, if_pos (hl2.trans h), corr.eval_add_slot]
          · rw [if_neg (fun h' => h (hl1.symm.trans h')), if_neg h,
              if_neg (fun h' => h (hl2.symm.trans h')), prev.eval_add_slot]
        eval_smul_slot := fun pre suf r u => by
          have hl : (pre ++ abarSmul r u :: suf).length = (pre ++ u :: suf).length := by
            simp [List.length_append]
          by_cases h : (pre ++ u :: suf).length = n + 1
          · rw [if_pos (hl.trans h), if_pos h, corr.eval_smul_slot]
          · rw [if_neg (fun h' => h (hl.symm.trans h')), if_neg h, prev.eval_smul_slot] }

lemma d1Rec_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A))
    (h : ∀ ys : List (Abar A), ys.length = xs.length → F ys = G ys) :
    d1Rec F xs = d1Rec G xs := by
  induction xs generalizing F G with
  | nil => rfl
  | cons u us ih =>
    simp only [d1Rec]
    rw [h (dsBar u :: us) rfl]
    congr 2
    exact ih (fun ws => F (u :: ws)) (fun ws => G (u :: ws))
      (fun ys hy => h (u :: ys) (by simp [hy]))

lemma dInt_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A))
    (h : ∀ ys : List (Abar A), ys.length = xs.length → F ys = G ys) :
    dIntEval (q := q) F xs = dIntEval (q := q) G xs := by
  simp only [dIntEval]
  rw [h xs rfl, d1Rec_congr_len F G xs h]

lemma d2Rec_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A))
    (h : ∀ ys : List (Abar A), ys.length + 1 = xs.length → F ys = G ys) :
    d2Rec F xs = d2Rec G xs := by
  induction xs generalizing F G with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v ws =>
      simp only [d2Rec]
      rw [h (mBar u v :: ws) (by simp)]
      congr 2
      exact ih (fun zs => F (u :: zs)) (fun zs => G (u :: zs))
        (fun ys hy => h (u :: ys) (by simp only [List.length_cons] at hy ⊢; omega))

lemma rightOuter_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A))
    (h : ∀ ys : List (Abar A), ys.length + 1 = xs.length → F ys = G ys) :
    rightOuter F xs = rightOuter G xs := by
  induction xs generalizing F G with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [rightOuter]
      rw [h [] rfl]
    | cons v ws =>
      exact ih (fun zs => F (u :: zs)) (fun zs => G (u :: zs))
        (fun ys hy => h (u :: ys) (by simp only [List.length_cons] at hy ⊢; omega))

lemma bHoch_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A))
    (h : ∀ ys : List (Abar A), ys.length + 1 = xs.length → F ys = G ys) :
    bHochEval (q := q) F xs = bHochEval (q := q) G xs := by
  cases xs with
  | nil => rfl
  | cons u us =>
    simp only [bHochEval]
    rw [h us rfl, rightOuter_congr_len F G (u :: us) h, d2Rec_congr_len F G (u :: us) h]

lemma gUpto_mono {R : Type} [CommRing R] (invNat : Nat → R)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) (g0 : Poly R × Poly R) (hg0 : IsHomog (!q) g0) :
    ∀ (m n : Nat) (xs : List (Abar (deRhamA1 R))),
      m ≤ n → xs.length ≤ m →
      (gUpto invNat F g0 hg0 n).eval xs = (gUpto invNat F g0 hg0 m).eval xs := by
  intro m n xs hmn hlen
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hmk' : m ≤ k := by omega
      have hne : xs.length ≠ k + 1 := by omega
      change (if xs.length = k + 1 then _ else (gUpto invNat F g0 hg0 k).eval xs) = _
      rw [if_neg hne]
      exact ih hmk'

lemma gUpto_spec {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) (hF : IsTotalCocycle F)
    (g0 : Poly R × Poly R) (hg0 : IsHomog (!q) g0) (hg0_eq : dsProd (deRhamA1 R) g0 = F.eval []) :
    ∀ (n : Nat) (xs : List (Abar (deRhamA1 R))),
      xs.length ≤ n → totalDiffEval (q := !q) (gUpto invNat F g0 hg0 n).eval xs = F.eval xs := by
  intro n
  induction n with
  | zero =>
    intro xs hlen
    have hnil : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hlen
    subst hnil
    simp [totalDiffEval, bHochEval, dIntEval, d1Rec, gUpto, hg0_eq]
  | succ n ih =>
    intro xs hlen
    by_cases hlt : xs.length ≤ n
    · have hd : dIntEval (q := !q) (gUpto invNat F g0 hg0 (n + 1)).eval xs =
          dIntEval (q := !q) (gUpto invNat F g0 hg0 n).eval xs :=
        dInt_congr_len _ _ xs (fun ys hy =>
          gUpto_mono invNat F g0 hg0 n (n + 1) ys (Nat.le_succ n) (by omega))
      have hb : bHochEval (q := !q) (gUpto invNat F g0 hg0 (n + 1)).eval xs =
          bHochEval (q := !q) (gUpto invNat F g0 hg0 n).eval xs :=
        bHoch_congr_len _ _ xs (fun ys hy =>
          gUpto_mono invNat F g0 hg0 n (n + 1) ys (Nat.le_succ n) (by omega))
      simp only [totalDiffEval]
      rw [hd, hb]
      exact ih xs hlt
    · have heq : xs.length = n + 1 := by omega
      set prev := gUpto invNat F g0 hg0 n
      set rem := restrictLen (n + 1) (subCochain F (castCochain (Bool.not_not q) (bHochCochain prev)))
      set corr := homotopyK invNat rem
      have hd_corr : dIntEval (q := !q) (gUpto invNat F g0 hg0 (n + 1)).eval xs =
          dIntEval (q := !q) corr.eval xs := by
        refine dInt_congr_len _ _ xs (fun ys hy => ?_)
        change (if ys.length = n + 1 then corr.eval ys else prev.eval ys) = corr.eval ys
        rw [if_pos (hy.trans heq)]
      have hb_prev : bHochEval (q := !q) (gUpto invNat F g0 hg0 (n + 1)).eval xs =
          bHochEval (q := !q) prev.eval xs := by
        refine bHoch_congr_len _ _ xs (fun ys hy => ?_)
        have hne : ys.length ≠ n + 1 := by omega
        change (if ys.length = n + 1 then corr.eval ys else prev.eval ys) = prev.eval ys
        rw [if_neg hne]
      have hd_rem_zero : ∀ ys : List (Abar (deRhamA1 R)),
          (dIntCochain rem).eval ys = (0, 0) := by
        intro ys
        simp only [dIntCochain]
        by_cases hys : ys.length = n + 1
        · have hd_ys : dIntEval (q := q) rem.eval ys =
              dIntEval (q := q) (subCochain F (castCochain (Bool.not_not q) (bHochCochain prev))).eval ys := by
            refine dInt_congr_len _ _ ys (fun zs hz => ?_)
            simp only [rem, restrictLen]
            rw [if_pos (hz.trans hys)]
          rw [hd_ys]
          have hsub_fn : (subCochain F (castCochain (Bool.not_not q) (bHochCochain prev))).eval =
              fun zs => prodSub (F.eval zs) (bHochEval (q := !q) prev.eval zs) := rfl
          have hd_sub : dIntEval (q := q) (subCochain F (castCochain (Bool.not_not q) (bHochCochain prev))).eval ys =
              prodSub (dIntEval (q := q) F.eval ys)
                      (dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys) :=
            dIntEval_sub q F.eval (bHochEval (q := !q) prev.eval) ys
          have hcoc : prodAdd (dIntEval (q := q) F.eval ys) (bHochEval (q := q) F.eval ys) = (0, 0) :=
            hF ys
          have hdb := dInt_bHoch_add (!q) prev ys
          have hnot : (!(!q)) = q := Bool.not_not q
          have hdb_q : prodAdd (dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys)
                               (bHochEval (q := q) (dIntEval (q := !q) prev.eval) ys) = (0, 0) := by
            cases q <;> exact hdb
          have hih_b : bHochEval (q := q) (dIntEval (q := !q) prev.eval) ys =
              bHochEval (q := q) (fun zs => prodSub (F.eval zs) (bHochEval (q := !q) prev.eval zs)) ys := by
            refine bHoch_congr_len _ _ ys (fun zs hz => ?_)
            have hzs : zs.length ≤ n := by omega
            have htot := ih zs hzs
            simp only [totalDiffEval] at htot
            have htot1 := congrArg Prod.fst htot
            have htot2 := congrArg Prod.snd htot
            simp only [prodAdd] at htot1 htot2
            refine Prod.ext ?_ ?_
            · change (dIntEval (q := !q) prev.eval zs).1 = (F.eval zs).1 - (bHochEval (q := !q) prev.eval zs).1
              calc (dIntEval (q := !q) prev.eval zs).1
                  = ((dIntEval (q := !q) prev.eval zs).1 + (bHochEval (q := !q) prev.eval zs).1) -
                      (bHochEval (q := !q) prev.eval zs).1 := by abel
                _ = (F.eval zs).1 - (bHochEval (q := !q) prev.eval zs).1 := by rw [htot1]
            · change (dIntEval (q := !q) prev.eval zs).2 = (F.eval zs).2 - (bHochEval (q := !q) prev.eval zs).2
              calc (dIntEval (q := !q) prev.eval zs).2
                  = ((dIntEval (q := !q) prev.eval zs).2 + (bHochEval (q := !q) prev.eval zs).2) -
                      (bHochEval (q := !q) prev.eval zs).2 := by abel
                _ = (F.eval zs).2 - (bHochEval (q := !q) prev.eval zs).2 := by rw [htot2]
          have hb_sub : bHochEval (q := q) (fun zs => prodSub (F.eval zs) (bHochEval (q := !q) prev.eval zs)) ys =
              prodSub (bHochEval (q := q) F.eval ys)
                      (bHochEval (q := q) (bHochEval (q := !q) prev.eval) ys) :=
            bHochEval_sub q F.eval (bHochEval (q := !q) prev.eval) ys
          have hbsq : bHochEval (q := q) (bHochEval (q := !q) prev.eval) ys = (0, 0) := by
            have h := bHoch_sq (!q) prev ys
            cases q <;> exact h
          have hbd_eq : bHochEval (q := q) (dIntEval (q := !q) prev.eval) ys = bHochEval (q := q) F.eval ys := by
            rw [hih_b, hb_sub, hbsq, prodSub_zero]
          rw [hbd_eq] at hdb_q
          rw [hd_sub]
          have hcoc1 := congrArg Prod.fst hcoc
          have hcoc2 := congrArg Prod.snd hcoc
          have hdb1 := congrArg Prod.fst hdb_q
          have hdb2 := congrArg Prod.snd hdb_q
          simp only [prodAdd] at hcoc1 hcoc2 hdb1 hdb2
          refine Prod.ext ?_ ?_
          · change (dIntEval (q := q) F.eval ys).1 - (dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys).1 = 0
            calc (dIntEval (q := q) F.eval ys).1 - (dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys).1
                = ((dIntEval (q := q) F.eval ys).1 + (bHochEval (q := q) F.eval ys).1) -
                    ((dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys).1 + (bHochEval (q := q) F.eval ys).1) := by abel
              _ = 0 - 0 := by rw [hcoc1, hdb1]
              _ = 0 := sub_zero 0
          · change (dIntEval (q := q) F.eval ys).2 - (dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys).2 = 0
            calc (dIntEval (q := q) F.eval ys).2 - (dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys).2
                = ((dIntEval (q := q) F.eval ys).2 + (bHochEval (q := q) F.eval ys).2) -
                    ((dIntEval (q := q) (bHochEval (q := !q) prev.eval) ys).2 + (bHochEval (q := q) F.eval ys).2) := by abel
              _ = 0 - 0 := by rw [hcoc2, hdb2]
              _ = 0 := sub_zero 0
        · have hd_ys : dIntEval (q := q) rem.eval ys = dIntEval (q := q) (fun _ => (0, 0)) ys := by
            refine dInt_congr_len _ _ ys (fun zs hz => ?_)
            simp only [rem, restrictLen]
            rw [if_neg (by omega)]
          rw [hd_ys]
          have hd1_0 : ∀ zs : List (Abar (deRhamA1 R)),
              d1Rec (fun _ : List (Abar (deRhamA1 R)) => ((0 : Poly R), (0 : Poly R))) zs = (0, 0) := by
            intro zs
            induction zs with
            | nil => rfl
            | cons z zs ihz => simp only [d1Rec]; rw [ihz, prodSgn_zero, prodAdd_zero]
          simp [dIntEval, dsProd, d0_zero, d1_zero, hd1_0 ys]
      cases xs with
      | nil => simp at heq
      | cons u us =>
        have hkeq := homotopyK_eq invNat hinv rem u us
        have hK_rem_zero : (homotopyK invNat (dIntCochain rem)).eval (u :: us) = (0, 0) := by
          cases u with
          | inl _ => rfl
          | inr y => simp [homotopyK, hd_rem_zero]
        rw [hK_rem_zero, prodAdd_zero] at hkeq
        have hrem_val : rem.eval (u :: us) = prodSub (F.eval (u :: us)) (bHochEval (q := !q) prev.eval (u :: us)) := by
          simp only [rem, restrictLen, if_pos heq, subCochain, castCochain, bHochCochain]
        simp only [totalDiffEval]
        rw [hd_corr, hb_prev, hkeq, hrem_val]
        rcases F.eval (u :: us) with ⟨a0, a1⟩
        rcases bHochEval (q := !q) prev.eval (u :: us) with ⟨b0, b1⟩
        simp only [prodAdd_mk, prodSub_mk, Prod.mk.injEq]
        constructor <;> abel

def buildCoboundary {R : Type} [CommRing R] (invNat : Nat → R)
    (_hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) (_hF : IsTotalCocycle F)
    (g0 : Poly R × Poly R) (hg0 : IsHomog (!q) g0) (_hg0_eq : dsProd (deRhamA1 R) g0 = F.eval []) :
    HochCochain (deRhamA1 R) (!q) where
  eval xs := (gUpto invNat F g0 hg0 xs.length).eval xs
  eval_parity xs := (gUpto invNat F g0 hg0 xs.length).eval_parity xs
  eval_add_slot pre suf u v hv := by
    have hl1 : (pre ++ abarAdd u v hv :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    have hl2 : (pre ++ v :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    rw [hl1, hl2]
    exact (gUpto invNat F g0 hg0 (pre ++ u :: suf).length).eval_add_slot pre suf u v hv
  eval_smul_slot pre suf r u := by
    have hl : (pre ++ abarSmul r u :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    rw [hl]
    exact (gUpto invNat F g0 hg0 (pre ++ u :: suf).length).eval_smul_slot pre suf r u

lemma buildCoboundary_spec {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1)
    {q : Bool} (F : HochCochain (deRhamA1 R) q) (hF : IsTotalCocycle F)
    (g0 : Poly R × Poly R) (hg0 : IsHomog (!q) g0) (hg0_eq : dsProd (deRhamA1 R) g0 = F.eval [])
    (xs : List (Abar (deRhamA1 R))) :
    totalDiffEval (q := !q) (buildCoboundary invNat hinv F hF g0 hg0 hg0_eq).eval xs = F.eval xs := by
  have hspec := gUpto_spec invNat hinv F hF g0 hg0 hg0_eq xs.length xs (Nat.le_refl _)
  have hd : dIntEval (q := !q) (buildCoboundary invNat hinv F hF g0 hg0 hg0_eq).eval xs =
      dIntEval (q := !q) (gUpto invNat F g0 hg0 xs.length).eval xs := by
    refine dInt_congr_len _ _ xs (fun ys hy => ?_)
    change (gUpto invNat F g0 hg0 ys.length).eval ys = (gUpto invNat F g0 hg0 xs.length).eval ys
    rw [hy]
  have hb : bHochEval (q := !q) (buildCoboundary invNat hinv F hF g0 hg0 hg0_eq).eval xs =
      bHochEval (q := !q) (gUpto invNat F g0 hg0 xs.length).eval xs := by
    refine bHoch_congr_len _ _ xs (fun ys hy => ?_)
    change (gUpto invNat F g0 hg0 ys.length).eval ys = (gUpto invNat F g0 hg0 xs.length).eval ys
    exact (gUpto_mono invNat F g0 hg0 ys.length xs.length ys (by omega) (Nat.le_refl _)).symm
  simp only [totalDiffEval] at hspec ⊢
  rw [hd, hb]
  exact hspec

lemma deRhamA1_part2 (R : Type) [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) :
    ∃ A : AugSuperDGA R (Poly R) (Poly R), IsDeRhamA1 A ∧
      (∀ f : Poly R, A.d0 f = 0 ↔ f = A.smul0 (A.eps f) A.one) ∧
      (∀ ω : Poly R, ∃ f : Poly R, A.d0 f = ω) ∧
      (∀ F : HochCochain A true, IsTotalCocycle F →
        IsTotalCoboundary (q := true) (fun xs =>
          prodSub (F.eval xs)
                  ((embed0Even (A := A) (A.smul0 (A.eps (F.eval []).1) A.one)).eval xs))) ∧
      (∀ r : R, IsTotalCoboundary (q := true)
          (embed0Even (A := A) (A.smul0 r A.one)).eval ↔ r = 0) ∧
      (∀ F : HochCochain A false, IsTotalCocycle F → IsTotalCoboundary (q := false) F.eval) := by
  refine ⟨deRhamA1 R, isDeRhamA1_deRhamA1 R, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hd
      have hint := polyInt_polyDeriv invNat hinv f
      change polyDeriv f = 0 at hd
      have hz : polyInt invNat 0 = (0 : Poly R) :=
        poly_ext (fun n => by cases n <;> simp [polyInt])
      rw [hd, hz] at hint
      have heq : f = polyConst (f.coeff 0) := by
        have := congrArg (fun t => t + polyConst (f.coeff 0)) hint.symm
        simpa [sub_add_cancel, zero_add] using this
      rw [heq]
      refine poly_ext (fun n => ?_)
      cases n <;> simp [deRhamA1, polySmul]
    · intro hf
      rw [hf]
      refine poly_ext (fun n => ?_)
      simp [deRhamA1, polyDeriv, polySmul]
  · intro ω
    exact ⟨polyInt invNat ω, polyDeriv_polyInt invNat hinv ω⟩
  · intro F hF
    let c : Poly R := (deRhamA1 R).smul0 ((deRhamA1 R).eps (F.eval []).1) (deRhamA1 R).one
    let F' : HochCochain (deRhamA1 R) true := subCochain F (embed0Even (A := deRhamA1 R) c)
    have hF' : IsTotalCocycle F' := by
      intro xs
      have htot_sub : totalDiffEval (q := true) F'.eval xs =
          prodSub (totalDiffEval (q := true) F.eval xs)
                  (totalDiffEval (q := true) (embed0Even (A := deRhamA1 R) c).eval xs) :=
        totalDiffEval_sub true F.eval (embed0Even (A := deRhamA1 R) c).eval xs
      have hdc : (deRhamA1 R).d0 c = 0 := by
        refine poly_ext (fun n => ?_)
        simp [c, deRhamA1, polyDeriv, polySmul]
      rw [htot_sub, hF xs, embed0Even_totalDiff, hdc, neg_zero]
      have he0 : (embed0Odd (A := deRhamA1 R) 0).eval xs = (0, 0) := by
        cases xs <;> rfl
      rw [he0, prodSub_zero]
    have hF0 : F'.eval [] = (0, 0) := by
      have htot0 := hF []
      simp only [totalDiffEval, bHochEval, dIntEval, d1Rec, prodSgn_zero, prodSub_zero, prodAdd_zero,
        dsProd, deRhamA1] at htot0
      have hp0 := F.eval_parity []
      simp only [listSPar, Bool.xor_false, ↓reduceIte] at hp0
      have hd0 : polyDeriv (F.eval []).1 = 0 := by
        have := congrArg Prod.snd htot0
        simp only [neg_eq_zero] at this
        exact this
      have hint := polyInt_polyDeriv invNat hinv (F.eval []).1
      have hz : polyInt invNat 0 = (0 : Poly R) :=
        poly_ext (fun n => by cases n <;> simp [polyInt])
      rw [hd0, hz] at hint
      have hf1 : (F.eval []).1 = c := by
        have hpc : (F.eval []).1 = polyConst ((F.eval []).1.coeff 0) := by
          have := congrArg (fun t => t + polyConst ((F.eval []).1.coeff 0)) hint.symm
          simpa [sub_add_cancel, zero_add] using this
        rw [hpc]
        refine poly_ext (fun n => ?_)
        cases n <;> simp [c, deRhamA1, polySmul]
      simp only [F', subCochain, embed0Even]
      refine Prod.ext ?_ ?_
      · change (F.eval []).1 - c = 0; rw [hf1, sub_self]
      · change (F.eval []).2 - 0 = 0; rw [hp0, sub_self]
    have hg0_eq : dsProd (deRhamA1 R) ((0 : Poly R), (0 : Poly R)) = F'.eval [] := by
      rw [hF0]; simp [dsProd, d0_zero, d1_zero]
    exact ⟨buildCoboundary invNat hinv F' hF' (0, 0) (isHomog_zero _) hg0_eq,
      fun xs => buildCoboundary_spec invNat hinv F' hF' (0, 0) (isHomog_zero _) hg0_eq xs⟩
  · intro r
    constructor
    · rintro ⟨G, hG⟩
      have h0 := hG []
      simp only [totalDiffEval, bHochEval, dIntEval, d1Rec, prodSgn_zero, prodSub_zero, prodAdd_zero,
        dsProd, deRhamA1, embed0Even] at h0
      have hc0 := congrArg (fun p : Poly R => p.coeff 0) (congrArg Prod.fst h0)
      simp [polySmul] at hc0
      exact hc0.symm
    · intro hr
      subst hr
      refine ⟨{ eval := fun _ => (0, 0)
                eval_parity := fun _ => isHomog_zero _
                eval_add_slot := fun _ _ _ _ _ => by simp
                eval_smul_slot := fun _ _ _ _ => (prodSmul_zero_right (deRhamA1 R) _).symm }, fun xs => ?_⟩
      have hd1z : ∀ zs : List (Abar (deRhamA1 R)),
          d1Rec (fun _ : List (Abar (deRhamA1 R)) => ((0 : Poly R), (0 : Poly R))) zs = (0, 0) := by
        intro zs; induction zs with | nil => rfl | cons _ _ ihz => simp only [d1Rec]; rw [ihz, prodSgn_zero, prodAdd_zero]
      have hd2z : ∀ zs : List (Abar (deRhamA1 R)),
          d2Rec (fun _ : List (Abar (deRhamA1 R)) => ((0 : Poly R), (0 : Poly R))) zs = (0, 0) := by
        intro zs; induction zs with | nil => rfl | cons _ zs' ihz => cases zs' with | nil => rfl | cons _ _ => simp only [d2Rec]; rw [ihz, prodSgn_zero, prodAdd_zero]
      have hroz : ∀ zs : List (Abar (deRhamA1 R)),
          rightOuter (fun _ : List (Abar (deRhamA1 R)) => ((0 : Poly R), (0 : Poly R))) zs = (0, 0) := by
        intro zs; induction zs with
        | nil => rfl
        | cons z zs' ihz => cases zs' with | nil => simp [rightOuter, mProd_zero_left] | cons _ _ => exact ihz
      have htot : totalDiffEval (q := false) (fun _ : List (Abar (deRhamA1 R)) => ((0 : Poly R), (0 : Poly R))) xs = (0, 0) := by
        cases xs with
        | nil => simp [totalDiffEval, bHochEval, dIntEval, d1Rec, dsProd, d0_zero, d1_zero]
        | cons u us =>
          simp only [totalDiffEval, dIntEval, bHochEval, dsProd, d0_zero, d1_zero, neg_zero,
            hd1z, hd2z, hroz, prodSgn_zero, prodSub_zero, mProd_zero_right, prodAdd_zero]
      rw [htot]
      cases xs with
      | nil =>
        refine Prod.ext (poly_ext (fun n => ?_)) rfl
        cases n <;> simp [embed0Even, deRhamA1, polySmul]
      | cons _ _ => rfl
  · intro F hF
    have hp0 : (F.eval []).1 = 0 := F.eval_parity []
    let g0 : Poly R × Poly R := (-(polyInt invNat (F.eval []).2), 0)
    have hg0 : IsHomog (!false) g0 := rfl
    have hg0_eq : dsProd (deRhamA1 R) g0 = F.eval [] := by
      change (-((deRhamA1 R).d1 0), -((deRhamA1 R).d0 (-(polyInt invNat (F.eval []).2)))) = F.eval []
      rw [d1_zero (deRhamA1 R), neg_zero, d0_neg (deRhamA1 R), neg_neg]
      change (0, polyDeriv (polyInt invNat (F.eval []).2)) = F.eval []
      rw [polyDeriv_polyInt invNat hinv]
      refine Prod.ext ?_ rfl
      rw [hp0]
    exact ⟨buildCoboundary invNat hinv F hF g0 hg0 hg0_eq,
      fun xs => buildCoboundary_spec invNat hinv F hF g0 hg0 hg0_eq xs⟩

end PolyProps

end Part2Poly

section Part3S1

def listProd {R : Type} [CommRing R] : List R → R
  | [] => 1
  | r :: rs => r * listProd rs

lemma listProd_append {R : Type} [CommRing R] (xs ys : List R) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, mul_assoc]

lemma listProd_ones {R : Type} [CommRing R] (n : Nat) :
    listProd (List.replicate n (1 : R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, listProd, ih]

lemma s1_eval_has_inl_zero {R : Type} [CommRing R] {q : Bool}
    (F : HochCochain (deRhamS1 R) q) (pre suf : List (Abar (deRhamS1 R)))
    (x : { a : R // (deRhamS1 R).eps a = 0 }) :
    F.eval (pre ++ Sum.inl x :: suf) = (0, 0) := by
  have hx : x.1 = 0 := x.2
  have hsub : (Sum.inl x : Abar (deRhamS1 R)) = Sum.inl ⟨0, rfl⟩ := by
    apply congrArg Sum.inl; exact Subtype.ext hx
  rw [hsub]
  exact eval_zero_inl F pre suf rfl

lemma s1_eval_map_inr {R : Type} [CommRing R] {q : Bool}
    (F : HochCochain (deRhamS1 R) q) (pre : List (Abar (deRhamS1 R))) (ys : List R) :
    F.eval (pre ++ List.map Sum.inr ys) =
      prodSmul (deRhamS1 R) (listProd ys)
        (F.eval (pre ++ List.replicate ys.length (Sum.inr 1))) := by
  induction ys generalizing pre with
  | nil => simp [listProd, prodSmul_one]
  | cons y ys ih =>
    simp only [List.map_cons, listProd, List.length_cons, List.replicate_succ]
    have hsm : (Sum.inr y : Abar (deRhamS1 R)) = abarSmul y (Sum.inr 1) := by
      simp [abarSmul, deRhamS1]
    have hs1 := F.eval_smul_slot pre (List.map Sum.inr ys) y (Sum.inr 1)
    rw [← hsm] at hs1
    rw [hs1]
    have h1 := ih (pre ++ [Sum.inr 1])
    simp only [List.append_assoc, List.singleton_append] at h1
    rw [h1, ← prodSmul_mul, mul_comm y (listProd ys)]

lemma s1_split_inl_or_map {R : Type} [CommRing R] (xs : List (Abar (deRhamS1 R))) :
    (∃ pre suf x, xs = pre ++ Sum.inl x :: suf) ∨
    (∃ ys : List R, xs = List.map Sum.inr ys) := by
  induction xs with
  | nil => exact Or.inr ⟨[], rfl⟩
  | cons u us ih =>
    cases u with
    | inl x => exact Or.inl ⟨[], us, x, rfl⟩
    | inr y =>
      rcases ih with ⟨pre, suf, x, hus⟩ | ⟨ys, hus⟩
      · exact Or.inl ⟨Sum.inr y :: pre, suf, x, by rw [hus]; rfl⟩
      · exact Or.inr ⟨y :: ys, by rw [hus]; rfl⟩

lemma rightOuter_append_singleton {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (G : List (Abar A) → A0 × A1)
    (xs : List (Abar A)) (last : Abar A) :
    rightOuter G (xs ++ [last]) = mProd A (G xs) (abarVal last) := by
  induction xs generalizing G with
  | nil => rfl
  | cons x xs ih =>
    have hne : xs ++ [last] ≠ [] := by simp
    cases hxs : xs ++ [last] with
    | nil => exact absurd hxs hne
    | cons y ys =>
      have hro : rightOuter G (x :: (y :: ys)) = rightOuter (fun zs => G (x :: zs)) (y :: ys) := rfl
      rw [List.cons_append, hxs, hro, ← hxs]
      exact ih (fun zs => G (x :: zs))

lemma list_eq_snoc {α : Type} (xs : List α) (h : xs ≠ []) :
    ∃ init : List α, ∃ last : α, xs = init ++ [last] := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨init, last, hxs⟩
      exact ⟨x :: init, last, by rw [hxs]; rfl⟩

lemma s1_listSPar_map_inr {R : Type} [CommRing R] (ys : List R) :
    listSPar (A := deRhamS1 R) (List.map Sum.inr ys) = false := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [listSPar, sPar, abarPar, ih]

lemma s1_d1Rec_zero {R : Type} [CommRing R] {q : Bool}
    (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))) :
    d1Rec F.eval xs = (0, 0) := by
  induction xs generalizing q F with
  | nil => rfl
  | cons u us ih =>
    simp only [d1Rec]
    have hds : F.eval (dsBar u :: us) = (0, 0) := by
      cases u with
      | inl x =>
        have : dsBar (Sum.inl x : Abar (deRhamS1 R)) = Sum.inr 0 := by
          simp [dsBar, deRhamS1]
        rw [this]
        exact eval_zero_inr F [] us
      | inr y =>
        have : dsBar (Sum.inr y : Abar (deRhamS1 R)) = Sum.inl ⟨0, rfl⟩ := by
          apply congrArg Sum.inl; apply Subtype.ext; simp [deRhamS1]
        rw [this]
        exact eval_zero_inl F [] us rfl
    rw [hds]
    change prodAdd (0, 0) (prodSgn (sPar u) (d1Rec (shiftCochain u F).eval us)) = (0, 0)
    rw [ih (shiftCochain u F), prodSgn_zero, prodAdd_zero]

lemma s1_mBar_zero {R : Type} [CommRing R] (u v : Abar (deRhamS1 R)) :
    mBar u v = match u, v with
      | Sum.inl _, Sum.inl _ => Sum.inl ⟨0, rfl⟩
      | Sum.inl _, Sum.inr _ => Sum.inr 0
      | Sum.inr _, Sum.inl _ => Sum.inr 0
      | Sum.inr _, Sum.inr _ => Sum.inl ⟨0, rfl⟩ := by
  cases u with
  | inl x =>
    have hx : x.1 = 0 := x.2
    cases v with
    | inl y =>
      apply congrArg Sum.inl; apply Subtype.ext
      simp [deRhamS1, hx]
    | inr y =>
      simp [mBar, deRhamS1, hx]
  | inr x =>
    cases v with
    | inl y =>
      have hy : y.1 = 0 := y.2
      simp [mBar, deRhamS1, hy]
    | inr y =>
      apply congrArg Sum.inl; apply Subtype.ext
      simp [deRhamS1]

lemma s1_d2Rec_zero {R : Type} [CommRing R] {q : Bool}
    (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))) :
    d2Rec F.eval xs = (0, 0) := by
  induction xs generalizing q F with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v ws =>
      simp only [d2Rec]
      have hm : F.eval (mBar u v :: ws) = (0, 0) := by
        rw [s1_mBar_zero]
        cases u <;> cases v
        · exact eval_zero_inl F [] ws rfl
        · exact eval_zero_inr F [] ws
        · exact eval_zero_inr F [] ws
        · exact eval_zero_inl F [] ws rfl
      rw [hm]
      change prodAdd (0, 0) (prodSgn (sPar u) (d2Rec (shiftCochain u F).eval (v :: ws))) = (0, 0)
      rw [ih (shiftCochain u F), prodSgn_zero, prodAdd_zero]

lemma s1_totalDiff_zero {R : Type} [CommRing R] (q : Bool)
    (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))) :
    totalDiffEval (q := q) F.eval xs = (0, 0) := by
  have hd : dIntEval (q := q) F.eval xs = (0, 0) := by
    simp only [dIntEval]
    rw [s1_d1Rec_zero F xs, prodSgn_zero, prodSub_zero]
    simp [dsProd, deRhamS1]
  have hb : bHochEval (q := q) F.eval xs = (0, 0) := by
    rcases s1_split_inl_or_map xs with ⟨pre, suf, x, heq⟩ | ⟨zs, heq⟩
    · rw [heq]
      cases pre with
      | nil =>
        simp only [List.nil_append, bHochEval]
        rw [s1_d2Rec_zero F (Sum.inl x :: suf), prodSgn_zero, prodSub_zero]
        have hx : x.1 = 0 := x.2
        have hval : abarVal (Sum.inl x : Abar (deRhamS1 R)) = (0, 0) := by
          simp [abarVal, hx]
        have hro : rightOuter F.eval (Sum.inl x :: suf) = (0, 0) := by
          cases suf with
          | nil => simp [rightOuter, hval, mProd_zero_right]
          | cons z zs' =>
            rcases list_eq_snoc (z :: zs') (by simp) with ⟨init, last, hzz⟩
            have hfull : (Sum.inl x :: (z :: zs')) = (Sum.inl x :: init) ++ [last] := by
              rw [hzz]; rfl
            have h0 : F.eval (Sum.inl x :: init) = (0, 0) := s1_eval_has_inl_zero F [] init x
            rw [hfull, rightOuter_append_singleton, h0, mProd_zero_left]
        rw [hval, mProd_zero_left, prodSgn_zero, hro, prodAdd_zero]
      | cons w ws =>
        simp only [List.cons_append, bHochEval]
        rw [s1_d2Rec_zero F (w :: (ws ++ Sum.inl x :: suf)), prodSgn_zero, prodSub_zero]
        have hfus : F.eval (ws ++ Sum.inl x :: suf) = (0, 0) :=
          s1_eval_has_inl_zero F ws suf x
        have hro : rightOuter F.eval (w :: (ws ++ Sum.inl x :: suf)) = (0, 0) := by
          cases suf with
          | nil =>
            have hfull : w :: (ws ++ [Sum.inl x]) = (w :: ws) ++ [Sum.inl x] := rfl
            have hx : x.1 = 0 := x.2
            have hval : abarVal (Sum.inl x : Abar (deRhamS1 R)) = (0, 0) := by
              simp [abarVal, hx]
            rw [hfull, rightOuter_append_singleton, hval, mProd_zero_right]
          | cons z zs' =>
            rcases list_eq_snoc (z :: zs') (by simp) with ⟨init, last, hzz⟩
            have hfull : w :: (ws ++ Sum.inl x :: (z :: zs')) =
                (w :: ws ++ Sum.inl x :: init) ++ [last] := by
              rw [hzz]; simp [List.append_assoc]
            rw [hfull, rightOuter_append_singleton]
            have hzero : F.eval (w :: ws ++ Sum.inl x :: init) = (0, 0) := by
              simpa [List.cons_append] using s1_eval_has_inl_zero F (w :: ws) init x
            rw [hzero, mProd_zero_left]
        rw [hfus, mProd_zero_right, prodSgn_zero, hro, prodAdd_zero]
    · rw [heq]
      cases zs with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons, bHochEval]
        rw [s1_d2Rec_zero F (Sum.inr y :: List.map Sum.inr ys), prodSgn_zero, prodSub_zero]
        rcases list_eq_snoc (y :: ys) (by simp) with ⟨init, last, hyy⟩
        have hlen : ys.length = init.length := by
          have := congrArg List.length hyy
          simp at this
          omega
        have hprod : y * listProd ys = listProd init * last := by
          have := congrArg listProd hyy
          simp only [listProd, listProd_append] at this
          simpa [mul_one] using this
        have hus : F.eval (List.map Sum.inr ys) =
            prodSmul (deRhamS1 R) (listProd ys)
              (F.eval (List.replicate ys.length (Sum.inr 1))) := by
          simpa using s1_eval_map_inr F [] ys
        have hinit : F.eval (List.map Sum.inr init) =
            prodSmul (deRhamS1 R) (listProd init)
              (F.eval (List.replicate init.length (Sum.inr 1))) := by
          simpa using s1_eval_map_inr F [] init
        have hro : rightOuter F.eval (Sum.inr y :: List.map Sum.inr ys) =
            mProd (deRhamS1 R) (F.eval (List.map Sum.inr init)) (0, last) := by
          have hmap : (Sum.inr y :: List.map Sum.inr ys : List (Abar (deRhamS1 R))) =
              List.map Sum.inr init ++ [Sum.inr last] := by
            have := congrArg (List.map (Sum.inr : R → Abar (deRhamS1 R))) hyy
            simpa [List.map_append] using this
          rw [hmap, rightOuter_append_singleton]; rfl
        have hpar_us : IsHomog q (F.eval (List.map Sum.inr ys)) := by
          have hp := F.eval_parity (List.map Sum.inr ys)
          rwa [s1_listSPar_map_inr, Bool.xor_false] at hp
        have hpar_init : IsHomog q (F.eval (List.map Sum.inr init)) := by
          have hp := F.eval_parity (List.map Sum.inr init)
          rwa [s1_listSPar_map_inr, Bool.xor_false] at hp
        rw [hro]
        cases q
        · simp only [IsHomog] at hpar_us hpar_init
          have hpar1 : (F.eval (List.map Sum.inr ys)).1 = 0 := hpar_us
          have hpar2 : (F.eval (List.map Sum.inr init)).1 = 0 := hpar_init
          rcases h1 : F.eval (List.map Sum.inr ys) with ⟨a0, a1⟩
          rcases h2 : F.eval (List.map Sum.inr init) with ⟨b0, b1⟩
          rw [h1] at hpar1; rw [h2] at hpar2
          dsimp only at hpar1 hpar2
          subst hpar1; subst hpar2
          simp [abarVal, mProd, deRhamS1]
        · simp only [IsHomog] at hpar_us hpar_init
          rw [hus, hinit, hlen]
          have hmap_rep : ∀ k : Nat,
              List.replicate k (Sum.inr (1 : R) : Abar (deRhamS1 R)) =
              List.map Sum.inr (List.replicate k 1) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk => exact congrArg (Sum.inr 1 :: ·) ihk
          have hC_par : (F.eval (List.replicate init.length (Sum.inr 1))).2 = 0 := by
            have hp := F.eval_parity (List.replicate init.length (Sum.inr 1))
            have hsp : listSPar (A := deRhamS1 R) (List.replicate init.length (Sum.inr 1)) = false := by
              rw [hmap_rep init.length, s1_listSPar_map_inr]
            rwa [hsp] at hp
          rcases hC : F.eval (List.replicate init.length (Sum.inr 1)) with ⟨c0, c1⟩
          rw [hC] at hC_par
          dsimp only at hC_par
          subst hC_par
          simp only [sPar, abarPar, Bool.not_true, Bool.and_false, prodSgn_false, abarVal,
            prodSmul, deRhamS1, mul_zero, mProd, zero_mul, sub_zero, zero_sub]
          refine Prod.ext (add_zero 0) ?_
          calc -(listProd ys * c0 * y) + listProd init * c0 * last
              = -(y * listProd ys) * c0 + (listProd init * last) * c0 := by ring
            _ = -(listProd init * last) * c0 + (listProd init * last) * c0 := by rw [hprod]
            _ = 0 := by ring
  simp only [totalDiffEval, hd, hb, prodAdd_zero]

lemma s1_thetaPow_eval_ones {R : Type} [CommRing R] (p k : Nat) :
    (thetaPow R p).eval (List.replicate k (Sum.inr 1)) =
      if k = p then (1, 0) else (0, 0) := by
  have hprod : ∀ m : Nat, s1ListProd (R := R) (List.replicate m (Sum.inr 1)) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => simp [List.replicate_succ, s1ListProd, ihm]
  simp only [thetaPow, List.length_replicate, hprod]

lemma s1_thetaLinComb_eval_ones {R : Type} [CommRing R] (n k : Nat) (c : Nat → R)
    (hk : k < n) :
    thetaLinComb n c (List.replicate k (Sum.inr 1)) = (c k, 0) := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [thetaLinComb, s1_thetaPow_eval_ones]
    by_cases hkm : k = m
    · subst hkm
      have hlt_zero : ∀ j : Nat, j ≤ k →
          thetaLinComb j c (List.replicate k (Sum.inr 1)) = (0, 0) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ l ihl =>
          simp only [thetaLinComb, s1_thetaPow_eval_ones]
          rw [ihl (Nat.le_of_succ_le hj), if_neg (by omega), prodSmul_zero_right, prodAdd_zero]
      rw [hlt_zero k (Nat.le_refl k), if_pos rfl, zero_prodAdd]
      simp [prodSmul, deRhamS1]
    · have hkm' : k < m := by omega
      rw [ih hkm', if_neg hkm, prodSmul_zero_right, prodAdd_zero]

lemma deRhamS1_part3 (R : Type) [CommRing R] :
    (∀ (q : Bool) (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))),
      totalDiffEval (q := q) F.eval xs = (0, 0)) ∧
    (∀ a : R, IsTotalCoboundary (q := true) (embed0Even (A := deRhamS1 R) a).eval ↔ a = 0) ∧
    (∀ b : R, IsTotalCoboundary (q := false) (embed0Odd (A := deRhamS1 R) b).eval ↔ b = 0) ∧
    (∀ p : Nat, IsTotalCocycle (thetaPow R p)) ∧
    (∀ (n : Nat) (c : Nat → R),
      IsTotalCoboundary (q := true) (thetaLinComb n c) → ∀ k : Nat, k < n → c k = 0) ∧
    ((1 : R) ≠ 0 → ∀ (p : Nat), 1 ≤ p → ∀ a : R,
      ¬ IsTotalCoboundary (q := true)
          (fun xs => prodSub ((thetaPow R p).eval xs)
                             ((embed0Even (A := deRhamS1 R) a).eval xs))) := by
  refine ⟨s1_totalDiff_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    constructor
    · rintro ⟨G, hG⟩
      have h0 := hG []
      rw [s1_totalDiff_zero] at h0
      exact (congrArg Prod.fst h0).symm
    · intro ha
      subst ha
      refine ⟨embed0Odd (A := deRhamS1 R) 0, fun xs => ?_⟩
      rw [s1_totalDiff_zero]
      cases xs <;> rfl
  · intro b
    constructor
    · rintro ⟨G, hG⟩
      have h0 := hG []
      rw [s1_totalDiff_zero] at h0
      exact (congrArg Prod.snd h0).symm
    · intro hb
      subst hb
      refine ⟨embed0Even (A := deRhamS1 R) 0, fun xs => ?_⟩
      rw [s1_totalDiff_zero]
      cases xs <;> rfl
  · intro p xs
    exact s1_totalDiff_zero true (thetaPow R p) xs
  · intro n c ⟨G, hG⟩ k hk
    have hk_eq := hG (List.replicate k (Sum.inr 1))
    rw [s1_totalDiff_zero, s1_thetaLinComb_eval_ones n k c hk] at hk_eq
    exact (congrArg Prod.fst hk_eq).symm
  · intro h10 p hp a ⟨G, hG⟩
    have hp_eq := hG (List.replicate p (Sum.inr 1))
    rw [s1_totalDiff_zero] at hp_eq
    have hrep : List.replicate p (Sum.inr (1 : R) : Abar (deRhamS1 R)) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp at this
      omega
    have hemb : (embed0Even (A := deRhamS1 R) a).eval (List.replicate p (Sum.inr 1)) = (0, 0) := by
      cases hxs : List.replicate p (Sum.inr (1 : R) : Abar (deRhamS1 R)) with
      | nil => exact absurd hxs hrep
      | cons _ _ => rfl
    dsimp only at hp_eq
    rw [s1_thetaPow_eval_ones, if_pos rfl, hemb, prodSub_zero] at hp_eq
    exact h10 (congrArg Prod.fst hp_eq).symm

end Part3S1

end OMA.P_mo_143511

theorem OMA.solution : type_of% @OMA.S_mo_143511.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A0 A1 _ _ _ A q F xs
    exact ⟨OMA.P_mo_143511.dInt_sq q F xs,
           OMA.P_mo_143511.bHoch_sq q F xs,
           OMA.P_mo_143511.dInt_bHoch_add q F xs,
           OMA.P_mo_143511.totalDiff_sq q F xs⟩
  · intro R A0 A1 _ _ _ A
    exact ⟨fun a xs => ⟨OMA.P_mo_143511.embed0Even_bHoch a xs,
                       OMA.P_mo_143511.embed0Even_totalDiff a xs⟩,
           fun b xs => ⟨OMA.P_mo_143511.embed0Odd_bHoch b xs,
                       OMA.P_mo_143511.embed0Odd_totalDiff b xs⟩⟩
  · intro R _ invNat hinv
    exact OMA.P_mo_143511.deRhamA1_part2 R invNat hinv
  · intro R _
    exact OMA.P_mo_143511.deRhamS1_part3 R


