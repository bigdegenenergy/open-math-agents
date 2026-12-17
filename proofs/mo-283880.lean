import OMAStatements.S_mo_283880
import Mathlib

open OMA.S_mo_283880

namespace OMA.P_mo_283880

section Basic
variable {F A : Type}

theorem K_add_zero (K : BaseField F) (a : F) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem K_mul_one (K : BaseField F) (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

theorem K_mul_zero (K : BaseField F) (a : F) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.left_distrib, K.zero_add]
  calc K.mul a K.zero = K.add K.zero (K.mul a K.zero) := (K.zero_add _).symm
    _ = K.add (K.add (K.neg (K.mul a K.zero)) (K.mul a K.zero)) (K.mul a K.zero) := by
        rw [K.neg_add_cancel]
    _ = K.add (K.neg (K.mul a K.zero)) (K.add (K.mul a K.zero) (K.mul a K.zero)) :=
        K.add_assoc _ _ _
    _ = K.add (K.neg (K.mul a K.zero)) (K.mul a K.zero) := by rw [← h]
    _ = K.zero := K.neg_add_cancel _

theorem K_zero_mul (K : BaseField F) (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact K_mul_zero K a

theorem K_right_distrib (K : BaseField F) (a b c : F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

def kn (K : BaseField F) : ℕ → F → F
  | 0, _ => K.zero
  | n + 1, x => K.add (kn K n x) x

def kz (K : BaseField F) : ℤ → F → F
  | Int.ofNat n, x => kn K n x
  | Int.negSucc n, x => K.neg (kn K (n + 1) x)

def rn (R : Char2Ring A) : ℕ → A → A
  | 0, _ => R.zero
  | n + 1, x => R.add (rn R n x) x

def rz (R : Char2Ring A) : ℤ → A → A
  | Int.ofNat n, x => rn R n x
  | Int.negSucc n, x => rn R (n + 1) x

def cr (K : BaseField F) : CommRing F where
  zero := K.zero
  one := K.one
  add := K.add
  neg := K.neg
  mul := K.mul
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K_add_zero K
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := K_mul_one K
  zero_mul := K_zero_mul K
  mul_zero := K_mul_zero K
  left_distrib := K.left_distrib
  right_distrib := K_right_distrib K
  neg_add_cancel := K.neg_add_cancel
  mul_comm := K.mul_comm
  nsmul := kn K
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := kz K
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem R_add_zero (R : Char2Ring A) (x : A) : R.add x R.zero = x := by
  rw [R.add_comm]; exact R.zero_add x

theorem R_zero_mul (R : Char2Ring A) (x : A) : R.mul R.zero x = R.zero := by
  have h := R.right_distrib R.zero R.zero x
  rw [R.zero_add, R.add_self] at h; exact h

theorem R_mul_zero (R : Char2Ring A) (x : A) : R.mul x R.zero = R.zero := by
  have h := R.left_distrib x R.zero R.zero
  rw [R.zero_add, R.add_self] at h; exact h

def rr (R : Char2Ring A) : Ring A where
  zero := R.zero
  one := R.one
  add := R.add
  neg := id
  mul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R_add_zero R
  add_comm := R.add_comm
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  zero_mul := R_zero_mul R
  mul_zero := R_mul_zero R
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  neg_add_cancel := R.add_self
  nsmul := rn R
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := rz R
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem c2 (R : Char2Ring A) {u v : A} (h : R.add u v = R.zero) : u = v := by
  calc u = R.add u (R.add v v) := by rw [R.add_self, R_add_zero]
    _ = v := by rw [← R.add_assoc, h, R.zero_add]

theorem K_inv_ne (K : BaseField F) (a : F) (ha : a ≠ K.zero) : K.inv a ≠ K.zero := by
  intro h
  have := K.inv_mul_cancel a ha
  rw [h, K_zero_mul] at this
  exact K.zero_ne_one this

theorem K_mul_ne (K : BaseField F) (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  apply ha
  letI := cr K
  have hb' : K.inv b * b = 1 := K.inv_mul_cancel b hb
  have h' : a * b = 0 := h
  show a = 0
  linear_combination (K.inv b) * h' - a * hb'

theorem K_neg_ne (K : BaseField F) (a : F) (ha : a ≠ K.zero) : K.neg a ≠ K.zero := by
  intro h; apply ha
  letI := cr K
  have h' : -a = 0 := h
  show a = 0
  linear_combination -h'

end Basic

section Gen
variable {F A : Type} (K : BaseField F) (R : Char2Ring A) (M : MilnorSymbol K R)

theorem sym_one : M.sym K.one = R.zero := by
  have h := M.sym_mul K.one K.one K.zero_ne_one.symm K.zero_ne_one.symm
  rw [K.one_mul, R.add_self] at h
  exact h

theorem sym_sq (c : F) (hc : c ≠ K.zero) : M.sym (K.mul c c) = R.zero := by
  rw [M.sym_mul c c hc hc, R.add_self]

theorem sym_inv (a : F) (ha : a ≠ K.zero) : M.sym (K.inv a) = M.sym a := by
  have h := M.sym_mul (K.inv a) a (K_inv_ne K a ha) ha
  rw [K.inv_mul_cancel a ha, sym_one K R M] at h
  exact c2 R h.symm

theorem sym_neg (a : F) (ha : a ≠ K.zero) :
    M.sym (K.neg a) = R.add (M.sym (K.neg K.one)) (M.sym a) := by
  have e : K.neg a = K.mul (K.neg K.one) a := by
    letI := cr K
    show -a = -1 * a
    ring
  rw [e, M.sym_mul _ _ (K_neg_ne K _ K.zero_ne_one.symm) ha]

theorem sym_a_neg (a : F) (ha : a ≠ K.zero) : R.mul (M.sym a) (M.sym (K.neg a)) = R.zero := by
  by_cases h1 : a = K.one
  · subst h1; rw [sym_one K R M, R_zero_mul]
  have hia : K.inv a ≠ K.zero := K_inv_ne K a ha
  have hi1 : K.inv a ≠ K.one := by
    intro h; apply h1
    letI := cr K
    have hi : K.inv a * a = 1 := K.inv_mul_cancel a ha
    have h' : K.inv a = 1 := h
    show a = 1
    linear_combination hi - a * h'
  have hb : K.add K.one (K.neg (K.inv a)) ≠ K.zero := by
    intro h; apply hi1
    letI := cr K
    have h' : 1 + -K.inv a = 0 := h
    show K.inv a = 1
    linear_combination -h'
  have e : K.add K.one (K.neg a) = K.mul (K.neg a) (K.add K.one (K.neg (K.inv a))) := by
    letI := cr K
    have hi : K.inv a * a = 1 := K.inv_mul_cancel a ha
    show 1 + -a = -a * (1 + -K.inv a)
    linear_combination -hi
  have h2 := M.sym_mul (K.neg a) (K.add K.one (K.neg (K.inv a))) (K_neg_ne K a ha) hb
  rw [← e] at h2
  have st1 := M.steinberg a ha h1
  have st2 := M.steinberg (K.inv a) hia hi1
  rw [sym_inv K R M a ha] at st2
  have h3 : M.sym (K.neg a) = R.add (M.sym (K.add K.one (K.neg a)))
      (M.sym (K.add K.one (K.neg (K.inv a)))) := by
    rw [h2, R.add_assoc, R.add_self, R_add_zero]
  rw [h3, R.left_distrib, st1, st2, R.zero_add]

theorem sym_sq_eq (a : F) (ha : a ≠ K.zero) :
    R.mul (M.sym a) (M.sym a) = R.mul (M.sym a) (M.sym (K.neg K.one)) := by
  have h := sym_a_neg K R M a ha
  rw [sym_neg K R M a ha, R.left_distrib] at h
  exact (c2 R h).symm

theorem sym_comm (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    R.mul (M.sym a) (M.sym b) = R.mul (M.sym b) (M.sym a) := by
  have hab := sym_sq_eq K R M (K.mul a b) (K_mul_ne K a b ha hb)
  rw [M.sym_mul a b ha hb] at hab
  have hx := sym_sq_eq K R M a ha
  have hy := sym_sq_eq K R M b hb
  letI := rr R
  have hab' : (M.sym a + M.sym b) * (M.sym a + M.sym b) =
      (M.sym a + M.sym b) * M.sym (K.neg K.one) := hab
  have hx' : M.sym a * M.sym a = M.sym a * M.sym (K.neg K.one) := hx
  have hy' : M.sym b * M.sym b = M.sym b * M.sym (K.neg K.one) := hy
  have h2 : ∀ u : A, u + u = 0 := R.add_self
  show M.sym a * M.sym b = M.sym b * M.sym a
  apply eq_of_sub_eq_zero
  have e : M.sym a * M.sym b - M.sym b * M.sym a =
      ((M.sym a + M.sym b) * (M.sym a + M.sym b) - (M.sym a + M.sym b) * M.sym (K.neg K.one))
      - (M.sym a * M.sym a - M.sym a * M.sym (K.neg K.one))
      - (M.sym b * M.sym b - M.sym b * M.sym (K.neg K.one))
      - (M.sym b * M.sym a + M.sym b * M.sym a) := by noncomm_ring
  rw [e, hab', hx', hy']
  simp only [sub_self, h2, sub_zero]

theorem sym_binary (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) (hab : K.add a b ≠ K.zero) :
    R.mul (M.sym a) (M.sym b) =
      R.mul (M.sym (K.add a b)) (M.sym (K.mul (K.mul a b) (K.add a b))) := by
  generalize hc : K.add a b = c at hab ⊢
  have hci := K_inv_ne K c hab
  have hi : K.mul (K.inv c) c = K.one := K.inv_mul_cancel c hab
  have e1 : K.add K.one (K.neg (K.mul a (K.inv c))) = K.mul b (K.inv c) := by
    letI := cr K
    have hi' : K.inv c * c = 1 := hi
    have hc' : a + b = c := hc
    show 1 + -(a * K.inv c) = b * K.inv c
    linear_combination -hi' - K.inv c * hc'
  have ht0 : K.mul a (K.inv c) ≠ K.zero := K_mul_ne K a _ ha hci
  have ht1 : K.mul a (K.inv c) ≠ K.one := by
    intro h; apply hb
    letI := cr K
    have hi' : K.inv c * c = 1 := hi
    have hc' : a + b = c := hc
    have h' : a * K.inv c = 1 := h
    show b = 0
    linear_combination hc' - c * h' + a * hi'
  have st := M.steinberg _ ht0 ht1
  rw [e1, M.sym_mul a _ ha hci, M.sym_mul b _ hb hci, sym_inv K R M c hab] at st
  rw [M.sym_mul _ _ (K_mul_ne K a b ha hb) hab, M.sym_mul a b ha hb]
  have hxz := sym_comm K R M a c ha hab
  letI := rr R
  have st' : (M.sym a + M.sym c) * (M.sym b + M.sym c) = 0 := st
  have hxz' : M.sym a * M.sym c = M.sym c * M.sym a := hxz
  have h2 : ∀ u : A, u + u = 0 := R.add_self
  show M.sym a * M.sym b = M.sym c * (M.sym a + M.sym b + M.sym c)
  apply eq_of_sub_eq_zero
  have e : M.sym a * M.sym b - M.sym c * (M.sym a + M.sym b + M.sym c) =
      (M.sym a + M.sym c) * (M.sym b + M.sym c) - (M.sym a * M.sym c - M.sym c * M.sym a)
      - (M.sym c * M.sym a + M.sym c * M.sym a) - (M.sym c * M.sym b + M.sym c * M.sym b)
      - (M.sym c * M.sym c + M.sym c * M.sym c) := by noncomm_ring
  rw [e, st', hxz']
  simp only [sub_self, h2, sub_zero]

theorem tsw_append (q₁ q₂ : List F) :
    totalSW K R M (q₁ ++ q₂) = R.mul (totalSW K R M q₁) (totalSW K R M q₂) := by
  induction q₁ with
  | nil => simp only [List.nil_append, totalSW]; exact (R.one_mul _).symm
  | cons a q ih => simp only [List.cons_append, totalSW]; rw [ih, R.mul_assoc]

theorem tsw_iso {q₁ q₂ : List F} (h : WittIso K q₁ q₂) :
    totalSW K R M q₁ = totalSW K R M q₂ := by
  induction h with
  | refl q => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 => rw [tsw_append K R M, tsw_append K R M, ih1, ih2]
  | scale c a hc ha =>
    simp only [totalSW]
    rw [M.sym_mul _ _ (K_mul_ne K c c hc hc) ha, sym_sq K R M c hc, R.zero_add]
  | swap a b ha hb =>
    simp only [totalSW]
    have hc := sym_comm K R M a b ha hb
    letI := rr R
    have hc' : M.sym a * M.sym b = M.sym b * M.sym a := hc
    show (1 + M.sym a) * ((1 + M.sym b) * 1) = (1 + M.sym b) * ((1 + M.sym a) * 1)
    simp only [mul_one, mul_add, add_mul, one_mul, hc']
    abel
  | binary a b ha hb hab =>
    simp only [totalSW]
    have h1 := sym_binary K R M a b ha hb hab
    rw [M.sym_mul _ _ (K_mul_ne K a b ha hb) hab, M.sym_mul a b ha hb] at h1 ⊢
    letI := rr R
    have h1' : M.sym a * M.sym b =
        M.sym (K.add a b) * (M.sym a + M.sym b + M.sym (K.add a b)) := h1
    have h2 : ∀ u : A, u + u = 0 := R.add_self
    show (1 + M.sym a) * ((1 + M.sym b) * 1) =
      (1 + M.sym (K.add a b)) * ((1 + (M.sym a + M.sym b + M.sym (K.add a b))) * 1)
    apply eq_of_sub_eq_zero
    have e : (1 + M.sym a) * ((1 + M.sym b) * 1) -
        (1 + M.sym (K.add a b)) * ((1 + (M.sym a + M.sym b + M.sym (K.add a b))) * 1) =
        (M.sym a * M.sym b - M.sym (K.add a b) * (M.sym a + M.sym b + M.sym (K.add a b)))
        - (M.sym (K.add a b) + M.sym (K.add a b)) := by noncomm_ring
    rw [e, h1']
    simp only [sub_self, h2, sub_zero]

theorem pfister (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    totalSW K R M [K.one, K.neg a, K.neg b, K.mul a b] =
      R.add R.one (R.add (R.mul (M.sym a) (M.sym b))
        (R.mul (M.sym (K.neg K.one)) (M.sym (K.neg K.one)))) := by
  have hm1 : K.neg K.one ≠ K.zero := K_neg_ne K _ K.zero_ne_one.symm
  have hxe := sym_comm K R M a _ ha hm1
  have hye := sym_comm K R M b _ hb hm1
  have hxy := sym_comm K R M a b ha hb
  have hxx := sym_sq_eq K R M a ha
  have hyy := sym_sq_eq K R M b hb
  simp only [totalSW]
  rw [sym_one K R M, sym_neg K R M a ha, sym_neg K R M b hb, M.sym_mul a b ha hb]
  generalize M.sym a = x at *
  generalize M.sym b = y at *
  generalize M.sym (K.neg K.one) = e at *
  letI := rr R
  have hxe' : x * e = e * x := hxe
  have hye' : y * e = e * y := hye
  have hxy' : x * y = y * x := hxy
  have hxx' : x * x = x * e := hxx
  have hyy' : y * y = y * e := hyy
  have h2 : ∀ u : A, u + u = 0 := R.add_self
  show (1 + 0) * ((1 + (e + x)) * ((1 + (e + y)) * ((1 + (x + y)) * 1))) = 1 + (x * y + e * e)
  apply eq_of_sub_eq_zero
  have E : (1 + 0) * ((1 + (e + x)) * ((1 + (e + y)) * ((1 + (x + y)) * 1))) -
      (1 + (x * y + e * e)) =
    (-(y*e - e*y) - (x*e - e*x) - (x*e - e*x) + (x*x - x*e) - (x*y - y*x)
     - e*(x*e - e*x) - (x*e - e*x)*e
     - e*(x*y - y*x) - (x*e - e*x)*y - x*(y*e - e*y)
     - x*(x*e - e*x) + (x*x - x*e)*e
     - x*(x*y - y*x) + (x*x - x*e)*y - x*(y*e - e*y)
     - (y*e - e*y) - (y*e - e*y) + (y*y - y*e)
     - e*(y*e - e*y) - (y*e - e*y)*e
     + e*(y*y - y*e) - (y*e - e*y)*e
     - x*(y*e - e*y) + x*(y*y - y*e))
    + ((e + e) + (x + x) + (y + y) + (y*e + y*e) + (y*e + y*e) + (x*e + x*e) + (x*e + x*e)
       + (x*y + x*y) + (x*e*e + x*e*e) + (x*y*e + x*y*e) + (x*y*e + x*y*e)
       + (y*e*e + y*e*e)) := by
    noncomm_ring
  rw [E]
  simp only [hxe', hye', hxy', hxx', hyy', sub_self, mul_zero, zero_mul, neg_zero, h2,
    add_zero, sub_zero, zero_add]

end Gen

/-! Real model. -/

theorem sgn_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    decide (a * b < 0) = xor (decide (a < 0)) (decide (b < 0)) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · have : ¬ a * b < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
    simp [h1, h2, this]
  · have : a * b < 0 := mul_neg_of_neg_of_pos h1 h2
    simp [h1, not_lt.mpr h2.le, this]
  · have : a * b < 0 := mul_neg_of_pos_of_neg h1 h2
    simp [not_lt.mpr h1.le, h2, this]
  · have : ¬ a * b < 0 := not_lt.mpr (mul_pos h1 h2).le
    simp [not_lt.mpr h1.le, not_lt.mpr h2.le, this]

theorem sgnz (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    decide (a * b < 0) = xor (decide (a < 0)) (decide (b < 0)) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · have : ¬ a * b < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
    simp [h1, h2, this]
  · have : a * b < 0 := mul_neg_of_neg_of_pos h1 h2
    simp [h1, not_lt.mpr h2.le, this]
  · have : a * b < 0 := mul_neg_of_pos_of_neg h1 h2
    simp [not_lt.mpr h1.le, h2, this]
  · have : ¬ a * b < 0 := not_lt.mpr (mul_pos h1 h2).le
    simp [not_lt.mpr h1.le, not_lt.mpr h2.le, this]

def realM : MilnorSymbol ratField realKRing where
  sym := realSignSym
  sym_mul := by
    intro a b ha hb
    have ha' : a ≠ 0 := ha
    have hb' : b ≠ 0 := hb
    show realSignSym (a * b) = f2pAdd (realSignSym a) (realSignSym b)
    simp only [realSignSym, f2pAdd, Rat.num_neg, sgn_mul a b ha' hb', Bool.xor_false]
  steinberg := by
    intro a ha h1
    show f2pMul (realSignSym a) (realSignSym (1 + -a)) = ⟨false, false, false, false⟩
    simp only [realSignSym, f2pMul, Rat.num_neg]
    by_cases h : a < 0
    · have : ¬ (1 + -a < 0) := by linarith
      simp [h, this]
    · simp [h]

theorem real_ne {q₁ q₂ : List ℚ}
    (h : totalSW ratField realKRing realM q₁ ≠ totalSW ratField realKRing realM q₂) :
    ¬ WittIso ratField q₁ q₂ :=
  fun hw => h (tsw_iso ratField realKRing realM hw)

/-! 11-adic model. -/

theorem v11_pos (m : ℕ) (hm : 0 < m) :
    v11Nat m = if m % 11 = 0 then 1 + v11Nat (m / 11) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [v11Nat]

theorem p11_pos (m : ℕ) (hm : 0 < m) :
    part11Nat m = if m % 11 = 0 then part11Nat (m / 11) else m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [part11Nat]

theorem decomp (m : ℕ) (hm : 0 < m) :
    m = 11 ^ v11Nat m * part11Nat m ∧ part11Nat m % 11 ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [v11_pos m hm, p11_pos m hm]
    split_ifs with h
    · have h1 : 0 < m / 11 := by omega
      have h2 : m / 11 < m := by omega
      obtain ⟨e1, e2⟩ := ih (m / 11) h2 h1
      refine ⟨?_, e2⟩
      rw [pow_add, pow_one, mul_assoc, ← e1]; omega
    · exact ⟨by simp, h⟩

theorem uniq : ∀ (a b x y : ℕ), x % 11 ≠ 0 → y % 11 ≠ 0 → 11 ^ a * x = 11 ^ b * y →
    a = b ∧ x = y
  | 0, 0, x, y, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, b+1, x, y, hx, _, h => by
    exfalso; apply hx
    exact Nat.mod_eq_zero_of_dvd ⟨11 ^ b * y, by simp at h; rw [h]; ring⟩
  | a+1, 0, x, y, _, hy, h => by
    exfalso; apply hy
    exact Nat.mod_eq_zero_of_dvd ⟨11 ^ a * x, by simp at h; rw [← h]; ring⟩
  | a+1, b+1, x, y, hx, hy, h => by
    have h' : 11 ^ a * x = 11 ^ b * y := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 11)
      calc 11 * (11 ^ a * x) = 11 ^ (a + 1) * x := by ring
        _ = 11 ^ (b + 1) * y := h
        _ = 11 * (11 ^ b * y) := by ring
    obtain ⟨h1, h2⟩ := uniq a b x y hx hy h'
    exact ⟨by omega, h2⟩

theorem vp_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    v11Nat (m * n) = v11Nat m + v11Nat n ∧ part11Nat (m * n) = part11Nat m * part11Nat n := by
  obtain ⟨e1, p1⟩ := decomp m hm
  obtain ⟨e2, p2⟩ := decomp n hn
  obtain ⟨e3, p3⟩ := decomp (m * n) (Nat.mul_pos hm hn)
  have p4 : (part11Nat m * part11Nat n) % 11 ≠ 0 := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 11)).mp (Nat.dvd_of_mod_eq_zero h)
      with h' | h'
    · exact p1 (Nat.mod_eq_zero_of_dvd h')
    · exact p2 (Nat.mod_eq_zero_of_dvd h')
  refine uniq _ _ _ _ p3 p4 ?_
  rw [← e3]
  conv_lhs => rw [e1, e2]
  ring

theorem ns_mod (m : ℕ) : isNonSq11 m = isNonSq11 (m % 11) := by
  simp only [isNonSq11, Nat.mod_mod]

theorem ns_mul (x y : ℕ) (hx : x % 11 ≠ 0) (hy : y % 11 ≠ 0) :
    isNonSq11 (x * y) = xor (isNonSq11 x) (isNonSq11 y) := by
  rw [ns_mod (x * y), ns_mod x, ns_mod y, Nat.mul_mod]
  have key : ∀ i : Fin 11, ∀ j : Fin 11, i.val ≠ 0 → j.val ≠ 0 →
      isNonSq11 (i.val * j.val % 11) = xor (isNonSq11 i.val) (isNonSq11 j.val) := by decide
  exact key ⟨x % 11, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 11, Nat.mod_lt _ (by norm_num)⟩ hx hy

def Gz (x : ℤ) : Bool := decide (v11Nat x.natAbs % 2 = 1)
def Fz (x : ℤ) : Bool := xor (decide (x < 0)) (isNonSq11 (part11Nat x.natAbs))

theorem par_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [Nat.add_mod, h1, h2]

theorem bx4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

theorem Gz_mul (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : Gz (x * y) = xor (Gz x) (Gz y) := by
  unfold Gz
  rw [Int.natAbs_mul, (vp_mul _ _ (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)).1, par_add]

theorem Fz_mul (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : Fz (x * y) = xor (Fz x) (Fz y) := by
  unfold Fz
  have px := (decomp _ (Int.natAbs_pos.mpr hx)).2
  have py := (decomp _ (Int.natAbs_pos.mpr hy)).2
  rw [Int.natAbs_mul, (vp_mul _ _ (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)).2,
    ns_mul _ _ px py, sgnz x y hx hy]
  exact bx4 _ _ _ _

theorem q11_rep (r : ℚ) (n d : ℤ) (hn : n ≠ 0) (hd : d ≠ 0) (h : (n : ℚ) / d = r) :
    q11Sym r = ⟨false, xor (Gz n) (Gz d), xor (Fz n) (Fz d), false⟩ := by
  have hr : r ≠ 0 := by
    rw [← h]; exact div_ne_zero (by exact_mod_cast hn) (by exact_mod_cast hd)
  have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hden : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have cross : r.num * d = n * r.den := by
    have h1 : (r.num : ℚ) / r.den = n / d := by rw [Rat.num_div_den, h]
    rw [div_eq_div_iff (by exact_mod_cast r.den_nz) (by exact_mod_cast hd)] at h1
    exact_mod_cast h1
  have gq := congrArg Gz cross
  rw [Gz_mul _ _ hnum hd, Gz_mul _ _ hn hden] at gq
  have fq := congrArg Fz cross
  rw [Fz_mul _ _ hnum hd, Fz_mul _ _ hn hden] at fq
  have bsw : ∀ a b c e : Bool, xor a b = xor c e → xor a e = xor c b := by decide
  have hq : q11Sym r = ⟨false, xor (Gz r.num) (Gz (r.den : ℤ)),
      xor (Fz r.num) (Fz (r.den : ℤ)), false⟩ := by
    have h0 : decide ((r.den : ℤ) < 0) = false := decide_eq_false (by omega)
    simp only [q11Sym, Gz, Fz, Int.natAbs_natCast, par_add, h0, Bool.false_xor, Bool.xor_assoc]
  rw [hq, bsw _ _ _ _ gq, bsw _ _ _ _ fq]

theorem q11_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    q11Sym (a * b) = k11Add (q11Sym a) (q11Sym b) := by
  have han := Rat.num_ne_zero.mpr ha
  have hbn := Rat.num_ne_zero.mpr hb
  have had : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_nz
  have hbd : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_nz
  have eab : ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℤ) : ℚ) = a * b := by
    push_cast; rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  have ea : ((a.num : ℤ) : ℚ) / ((a.den : ℤ) : ℚ) = a := by push_cast; exact Rat.num_div_den a
  have eb : ((b.num : ℤ) : ℚ) / ((b.den : ℤ) : ℚ) = b := by push_cast; exact Rat.num_div_den b
  rw [q11_rep (a * b) _ _ (mul_ne_zero han hbn) (mul_ne_zero had hbd) eab,
    q11_rep a _ _ han had ea, q11_rep b _ _ hbn hbd eb,
    Gz_mul _ _ han hbn, Gz_mul _ _ had hbd, Fz_mul _ _ han hbn, Fz_mul _ _ had hbd]
  simp only [k11Add]
  congr 1 <;> first | rfl | exact bx4 _ _ _ _

theorem k11_shape (vA uA vB uB : Bool) :
    k11Mul ⟨false, vA, uA, false⟩ ⟨false, vB, uB, false⟩ =
      ⟨false, false, false, xor (vA && vB) (xor (vA && uB) (uA && vB))⟩ := by
  cases vA <;> cases uA <;> cases vB <;> cases uB <;> rfl

theorem Gz_nd (x : ℤ) (hx : x % 11 ≠ 0) : Gz x = false := by
  unfold Gz
  have h := Int.natAbs_eq x
  have hp : 0 < x.natAbs := by omega
  have hm : x.natAbs % 11 ≠ 0 := by omega
  rw [v11_pos _ hp, if_neg hm]; rfl

theorem Fz_res (x : ℤ) (hx : x % 11 ≠ 0) : Fz x = isNonSq11 ((x % 11).toNat) := by
  unfold Fz
  have h := Int.natAbs_eq x
  have ht : ((x % 11).toNat : ℤ) = x % 11 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hp : 0 < x.natAbs := by omega
  have hm : x.natAbs % 11 ≠ 0 := by omega
  rw [p11_pos _ hp, if_neg hm, ns_mod x.natAbs, ns_mod ((x % 11).toNat)]
  rcases h with h | h
  · have hx' : ¬ x < 0 := by omega
    have e : (x % 11).toNat % 11 = x.natAbs % 11 := by omega
    rw [e]; simp [hx']
  · have hx' : x < 0 := by omega
    have key : ∀ j : Fin 11, j.val ≠ 0 →
        xor true (isNonSq11 j.val) = isNonSq11 ((11 - j.val) % 11) := by decide
    have e : (x % 11).toNat % 11 = (11 - x.natAbs % 11) % 11 := by omega
    rw [e, decide_eq_true hx']
    exact key ⟨x.natAbs % 11, by omega⟩ hm

theorem Fz_neg (x : ℤ) (hx : x ≠ 0) : Fz (-x) = !(Fz x) := by
  unfold Fz
  rw [Int.natAbs_neg]
  rcases lt_or_gt_of_ne hx with h | h
  · have : ¬ (-x < 0) := by omega
    have h' : ¬ (0 < x) := by omega
    simp [h, this, h']
  · have : -x < 0 := by omega
    simp [this, h, not_lt.mpr h.le]

theorem q11_st (a : ℚ) (ha : a ≠ 0) (h1 : a ≠ 1) :
    k11Mul (q11Sym a) (q11Sym (1 + -a)) = ⟨false, false, false, false⟩ := by
  have han := Rat.num_ne_zero.mpr ha
  have hd0 : (0 : ℤ) < a.den := by exact_mod_cast a.den_pos
  have hdq : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hdn : (a.den : ℤ) - a.num ≠ 0 := by
    intro h; apply h1
    have e : a.num = (a.den : ℤ) := by omega
    have e' : (a.num : ℚ) = (a.den : ℚ) := by exact_mod_cast e
    rw [← Rat.num_div_den a, e', div_self hdq]
  have ea : ((a.num : ℤ) : ℚ) / ((a.den : ℤ) : ℚ) = a := by push_cast; exact Rat.num_div_den a
  have eb : ((((a.den : ℤ) - a.num) : ℤ) : ℚ) / ((a.den : ℤ) : ℚ) = 1 + -a := by
    push_cast; rw [sub_div, div_self hdq, Rat.num_div_den]; ring
  rw [q11_rep a _ _ han (by omega) ea, q11_rep (1 + -a) _ _ hdn (by omega) eb, k11_shape]
  have hcop : ¬ (a.num % 11 = 0 ∧ (a.den : ℤ) % 11 = 0) := by
    rintro ⟨hA, hB⟩
    have h11n : 11 ∣ a.num.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hA)
    have h11d : 11 ∣ a.den := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.Coprime.coprime_dvd_left h11n a.reduced).eq_one_of_dvd h11d
    omega
  by_cases hA : a.num % 11 = 0
  · have hB : (a.den : ℤ) % 11 ≠ 0 := fun h => hcop ⟨hA, h⟩
    have hC : ((a.den : ℤ) - a.num) % 11 = (a.den : ℤ) % 11 := by omega
    have hC' : ((a.den : ℤ) - a.num) % 11 ≠ 0 := by omega
    rw [Gz_nd _ hC', Gz_nd _ hB, Fz_res _ hC', Fz_res _ hB, hC]
    simp
  · by_cases hB : (a.den : ℤ) % 11 = 0
    · have hC : ((a.den : ℤ) - a.num) % 11 = (-a.num) % 11 := by omega
      have hC' : ((a.den : ℤ) - a.num) % 11 ≠ 0 := by omega
      have hnn : (-a.num) % 11 ≠ 0 := by omega
      rw [Gz_nd _ hA, Gz_nd _ hC', Fz_res _ hC', hC, ← Fz_res _ hnn, Fz_neg _ han]
      generalize Gz (a.den : ℤ) = g
      generalize Fz a.num = p
      generalize Fz (a.den : ℤ) = q
      cases g <;> cases p <;> cases q <;> rfl
    · rw [Gz_nd _ hA, Gz_nd _ hB]
      by_cases hC : ((a.den : ℤ) - a.num) % 11 = 0
      · have e : a.num % 11 = (a.den : ℤ) % 11 := by omega
        rw [Fz_res _ hA, Fz_res _ hB, e]
        simp
      · rw [Gz_nd _ hC]
        simp

def q11M : MilnorSymbol ratField k11Ring where
  sym := q11Sym
  sym_mul := fun a b ha hb => q11_mul a b ha hb
  steinberg := fun a ha h1 => q11_st a ha h1

theorem k11_ne {q₁ q₂ : List ℚ}
    (h : totalSW ratField k11Ring q11M q₁ ≠ totalSW ratField k11Ring q11M q₂) :
    ¬ WittIso ratField q₁ q₂ :=
  fun hw => h (tsw_iso ratField k11Ring q11M hw)

theorem v1 : v11Nat 1 = 0 := by rw [v11_pos 1 (by norm_num)]; simp
theorem v11v : v11Nat 11 = 1 := by rw [v11_pos 11 (by norm_num)]; simp [v1]
theorem pa1 : part11Nat 1 = 1 := by rw [p11_pos 1 (by norm_num)]; simp
theorem pa11 : part11Nat 11 = 1 := by rw [p11_pos 11 (by norm_num)]; simp [pa1]

theorem e1 : q11Sym 1 = ⟨false, false, false, false⟩ := by
  rw [q11_rep 1 1 1 (by norm_num) (by norm_num) (by norm_num)]
  simp [Gz, Fz, v1, pa1, isNonSq11]
theorem e11 : q11Sym 11 = ⟨false, true, false, false⟩ := by
  rw [q11_rep 11 11 1 (by norm_num) (by norm_num) (by norm_num)]
  simp [Gz, Fz, v1, pa1, v11v, pa11, isNonSq11]
theorem em11 : q11Sym (-11) = ⟨false, true, true, false⟩ := by
  rw [q11_rep (-11) (-11) 1 (by norm_num) (by norm_num) (by norm_num)]
  simp [Gz, Fz, v1, pa1, v11v, pa11, isNonSq11]
theorem em1 : q11Sym (-1) = ⟨false, false, true, false⟩ := by
  rw [q11_rep (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)]
  simp [Gz, Fz, v1, pa1, isNonSq11]

theorem r1 : realSignSym 1 = ⟨false, false, false, false⟩ := by simp [realSignSym]
theorem rm1 : realSignSym (-1) = ⟨false, true, false, false⟩ := by simp [realSignSym]

theorem rs (r : ℚ) : realM.sym r = realSignSym r := rfl
theorem qs (r : ℚ) : q11M.sym r = q11Sym r := rfl

end OMA.P_mo_283880

open OMA.P_mo_283880

theorem OMA.solution : type_of% @OMA.S_mo_283880.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F A K R M
    exact ⟨sym_one K R M, fun c hc => sym_sq K R M c hc, fun a ha => sym_inv K R M a ha,
      fun a ha => sym_a_neg K R M a ha, fun a ha => sym_sq_eq K R M a ha,
      fun a b ha hb => sym_comm K R M a b ha hb,
      fun a b ha hb hab => sym_binary K R M a b ha hb hab⟩
  · intro F A K R M
    exact ⟨tsw_append K R M, fun q₁ q₂ h => tsw_iso K R M h,
      fun a b ha hb => pfister K R M a b ha hb⟩
  · refine ⟨⟨realM, rfl⟩, ?_, ?_, ?_⟩ <;> apply real_ne <;>
      simp only [totalSW, rs, r1, rm1] <;> decide
  · refine ⟨⟨q11M, rfl⟩, ?_, ?_⟩ <;> apply k11_ne <;>
      simp only [totalSW, qs, e1, e11, em11, em1] <;> decide
