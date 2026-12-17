import OMAStatements.S_mo_368758
import Mathlib

open OMA.S_mo_368758

namespace OMA.P_mo_368758

theorem eh {α : Type} (E : EckmannHiltonData α) :
    (∀ x y, E.op1 x y = E.op2 x y) ∧
    (∀ x y, E.op1 x y = E.op1 y x) ∧
    (∀ x y z, E.op1 (E.op1 x y) z = E.op1 x (E.op1 y z)) := by
  have h12 : ∀ x y, E.op1 x y = E.op2 x y := fun x y => by
    calc E.op1 x y = E.op1 (E.op2 x E.e) (E.op2 E.e y) := by rw [E.op2_right_id, E.op2_left_id]
      _ = E.op2 (E.op1 x E.e) (E.op1 E.e y) := E.interchange _ _ _ _
      _ = E.op2 x y := by rw [E.op1_right_id, E.op1_left_id]
  refine ⟨h12, ?_, ?_⟩
  · intro x y
    calc E.op1 x y = E.op1 (E.op2 E.e x) (E.op2 y E.e) := by rw [E.op2_left_id, E.op2_right_id]
      _ = E.op2 (E.op1 E.e y) (E.op1 x E.e) := E.interchange _ _ _ _
      _ = E.op2 y x := by rw [E.op1_left_id, E.op1_right_id]
      _ = E.op1 y x := (h12 y x).symm
  · intro x y z
    calc E.op1 (E.op1 x y) z = E.op1 (E.op2 x y) (E.op2 E.e z) := by rw [E.op2_left_id, h12 x y]
      _ = E.op2 (E.op1 x E.e) (E.op1 y z) := E.interchange _ _ _ _
      _ = E.op2 x (E.op1 y z) := by rw [E.op1_right_id]
      _ = E.op1 x (E.op1 y z) := (h12 _ _).symm

def shiftInt : Bijection Int Int :=
  ⟨fun i => i + 1, fun i => i - 1, by intro x; omega, by intro x; omega⟩

theorem spec (C : LoopCategory) (Y : OmegaSpectrum C) :
    Nonempty (C.Equiv (C.loop (C.prodObj Int Y.space)) (C.prodObj Int Y.space)) :=
  ⟨C.equiv_trans (C.loop_prod Int Y.space)
    (C.equiv_trans (C.equiv_symm (C.prod_reindex shiftInt (fun n => C.loop (Y.space n))))
      (C.prod_map (fun i => Y.bond i)))⟩

def cyc (d : Nat) (hd : 0 < d) : Bijection (Fin d) (Fin d) where
  toFun i := if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else ⟨0, hd⟩
  invFun j := if h : j.val = 0 then ⟨d - 1, by omega⟩ else ⟨j.val - 1, by omega⟩
  left_inv := by
    intro i
    by_cases h : i.val + 1 < d
    · simp only [h, dite_true]
      apply Fin.ext
      simp
    · simp only [h, dite_false, dite_true]
      apply Fin.ext
      simp only
      omega
  right_inv := by
    intro j
    by_cases h : j.val = 0
    · simp only [h, dite_true]
      apply Fin.ext
      have : ¬ (d - 1 + 1 < d) := by omega
      first | (simp [this, h]; done) | (simp [this]; omega)
    · simp only [h, dite_false]
      apply Fin.ext
      have : j.val - 1 + 1 < d := by omega
      first | (simp [this, h]; omega) | (simp [this]; omega) | simp [this, h]

theorem cyc_val_lt (d : Nat) (hd : 0 < d) (i : Fin d) (h : i.val + 1 < d) :
    ((cyc d hd).toFun i).val = i.val + 1 := by
  simp [cyc, h]

theorem cyc_val_ge (d : Nat) (hd : 0 < d) (i : Fin d) (h : ¬ i.val + 1 < d) :
    ((cyc d hd).toFun i).val = 0 := by
  simp [cyc, h]

def cycKey (C : LoopCategory) (d : Nat) (Y : PeriodicLoopObj C d) (i : Fin d) :
    C.Equiv (C.loop (iterLoop C i.val Y.base))
      (iterLoop C ((cyc d Y.hd).toFun i).val Y.base) := by
  by_cases h : i.val + 1 < d
  · rw [cyc_val_lt d Y.hd i h]
    exact C.equiv_refl _
  · rw [cyc_val_ge d Y.hd i h]
    have h2 : i.val + 1 = d := by omega
    have : C.loop (iterLoop C i.val Y.base) = iterLoop C d Y.base :=
      (congrArg (fun n => iterLoop C n Y.base) h2 : _)
    rw [this]
    exact Y.period

theorem cycl (C : LoopCategory) (d : Nat) (Y : PeriodicLoopObj C d) :
    Nonempty (C.Equiv
        (C.loop (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)))
        (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base))) :=
  ⟨C.equiv_trans (C.loop_prod (Fin d) _)
    (C.equiv_trans (C.prod_map (cycKey C d Y))
      (C.prod_reindex (cyc d Y.hd) (fun j => iterLoop C j.val Y.base)))⟩

section GR
variable {A : GradedCommRing}

theorem mul_heq {p p' q q' : Int} (hp : p = p') (hq : q = q') {a : A.R p} {a' : A.R p'}
    {b : A.R q} {b' : A.R q'} (ha : HEq a a') (hb : HEq b b') :
    HEq (A.mul a b) (A.mul a' b') := by
  subst hp; subst hq
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact HEq.rfl

theorem add_heq {k k' : Int} (hk : k = k') {a b : A.R k} {a' b' : A.R k'}
    (ha : HEq a a') (hb : HEq b b') : HEq (A.add a b) (A.add a' b') := by
  subst hk
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact HEq.rfl

theorem zero_heq {k k' : Int} (hk : k = k') : HEq (A.zero k) (A.zero k') := by
  subst hk; exact HEq.rfl

theorem one_mul_heq {q : Int} (a : A.R q) : HEq (A.mul A.one a) a :=
  (cast_heq _ _).symm.trans (heq_of_eq (A.one_mul a))

theorem assoc_heq {p q r : Int} (a : A.R p) (b : A.R q) (c : A.R r) :
    HEq (A.mul (A.mul a b) c) (A.mul a (A.mul b c)) :=
  (cast_heq _ _).symm.trans (heq_of_eq (A.mul_assoc a b c))

theorem comm_heq {p q : Int} (a : A.R p) (b : A.R q) (h : koszulOdd p q = false) :
    HEq (A.mul a b) (A.mul b a) := by
  have := A.mul_comm a b
  rw [h, if_neg Bool.false_ne_true] at this
  exact (cast_heq _ _).symm.trans (heq_of_eq this)

theorem koszul_zero_left (q : Int) : koszulOdd 0 q = false := by simp [koszulOdd]

theorem koszul_zero_right (p : Int) : koszulOdd p 0 = false := by simp [koszulOdd]

theorem mul_one_heq {q : Int} (a : A.R q) : HEq (A.mul a A.one) a :=
  (comm_heq a A.one (koszul_zero_right q)).trans (one_mul_heq a)

theorem eq_zero_of_self_add {k : Int} (t : A.R k) (h : t = A.add t t) : t = A.zero k := by
  calc t = A.add (A.zero k) t := (A.zero_add t).symm
    _ = A.add (A.add (A.neg t) t) t := by rw [A.add_left_neg]
    _ = A.add (A.neg t) (A.add t t) := A.add_assoc _ _ _
    _ = A.add (A.neg t) t := by rw [← h]
    _ = A.zero k := A.add_left_neg t

theorem mul_zero' {p q : Int} (a : A.R p) : A.mul a (A.zero q) = A.zero (p + q) := by
  apply eq_zero_of_self_add
  rw [← A.left_distrib, A.zero_add]

end GR

section OP
variable {A : OnePeriodicGradedCommRing}

theorem unitPow_heq {k k' : Int} (h : k = k') : HEq (unitPow A k) (unitPow A k') := by
  subst h; exact HEq.rfl

theorem unitPow_negSucc (n : Nat) :
    HEq (unitPow A (Int.negSucc n)) (unitPowNeg A (n + 1)) := by
  have hh : -((n + 1 : Nat) : Int) = Int.negSucc n := by
    first | rfl | omega | simp [Int.negSucc_eq]
  exact cast_heq (congrArg A.R hh) (unitPowNeg A (n + 1))

theorem unitPowNeg_succ (n : Nat) :
    HEq (unitPowNeg A (n + 1)) (A.mul (unitPowNeg A n) A.uInv) := by
  show HEq (cast _ (A.mul (unitPowNeg A n) A.uInv)) _
  exact cast_heq _ _

theorem unitPow_neg (m : Nat) : HEq (unitPow A (-(m : Int))) (unitPowNeg A m) := by
  match m with
  | 0 =>
    refine (unitPow_heq (by simp : -((0 : Nat) : Int) = 0)).trans ?_
    exact HEq.rfl
  | n + 1 =>
    refine (unitPow_heq (by first | rfl | omega | simp [Int.negSucc_eq] :
      -(((n + 1 : Nat)) : Int) = Int.negSucc n)).trans ?_
    exact unitPow_negSucc n

theorem unitPow_succ (k : Int) : HEq (unitPow A (k + 1)) (A.mul (unitPow A k) A.u) := by
  match k with
  | Int.ofNat n =>
    refine (unitPow_heq (show Int.ofNat n + 1 = Int.ofNat (n + 1) from rfl)).trans ?_
    exact HEq.rfl
  | Int.negSucc n =>
    have e1 : Int.negSucc n + 1 = -((n : Nat) : Int) := by
      first | omega | (rw [Int.negSucc_eq]; omega)
    refine (unitPow_heq e1).trans ((unitPow_neg n).trans ?_)
    symm
    have h1 : HEq (unitPow A (Int.negSucc n)) (A.mul (unitPowNeg A n) A.uInv) :=
      (unitPow_negSucc n).trans (unitPowNeg_succ n)
    have e2 : Int.negSucc n = -((n : Nat) : Int) + -1 := by
      first | omega | (rw [Int.negSucc_eq]; omega)
    refine (mul_heq e2 rfl h1 HEq.rfl).trans ?_
    refine (assoc_heq _ _ _).trans ?_
    refine (mul_heq rfl (by omega) HEq.rfl (heq_of_eq A.uInv_mul_u)).trans ?_
    exact mul_one_heq _

theorem unitPow_pred (k : Int) : HEq (A.mul (unitPow A k) A.uInv) (unitPow A (k - 1)) := by
  have h1 : HEq (unitPow A k) (A.mul (unitPow A (k - 1)) A.u) :=
    (unitPow_heq (by omega : k = (k - 1) + 1)).trans (unitPow_succ (k - 1))
  refine (mul_heq (by omega : k = k - 1 + 1) rfl h1 HEq.rfl).trans ?_
  refine (assoc_heq _ _ _).trans ?_
  refine (mul_heq rfl (by omega : (1 : Int) + -1 = 0) HEq.rfl (heq_of_eq A.u_mul_uInv)).trans ?_
  exact mul_one_heq _

theorem unitPow_add (p q : Int) :
    HEq (A.mul (unitPow A p) (unitPow A q)) (unitPow A (p + q)) := by
  induction q using Int.induction_on with
  | zero => exact (mul_one_heq _).trans (unitPow_heq (by omega))
  | succ i ih =>
    refine (mul_heq rfl rfl HEq.rfl (unitPow_succ _)).trans ?_
    refine (assoc_heq _ _ _).symm.trans ?_
    refine (mul_heq rfl rfl ih HEq.rfl).trans ?_
    refine (unitPow_succ _).symm.trans ?_
    exact unitPow_heq (by omega)
  | pred i ih =>
    refine (mul_heq rfl rfl HEq.rfl (unitPow_pred _).symm).trans ?_
    refine (assoc_heq _ _ _).symm.trans ?_
    refine (mul_heq rfl rfl ih HEq.rfl).trans ?_
    refine (unitPow_pred _).trans ?_
    exact unitPow_heq (by omega)

theorem laurent_heq (k : Int) (r : A.R 0) :
    HEq (laurentMap A k r) (A.mul r (unitPow A k)) := cast_heq _ _

theorem mul_unitPow_zero {p j : Int} (hj : j = 0) (a : A.R p) :
    HEq (A.mul a (unitPow A j)) a := by
  subst hj; exact mul_one_heq a

theorem char_two (k : Int) (x : A.R k) : A.add x x = A.zero k := by
  have hw : A.mul A.u A.u = A.neg (A.mul A.u A.u) := by
    have := A.mul_comm A.u A.u
    rw [if_pos (by first | rfl | decide | simp [koszulOdd] : koszulOdd 1 1 = true)] at this
    exact eq_of_heq ((cast_heq _ _).symm.trans (heq_of_eq this))
  have hww : A.add (A.mul A.u A.u) (A.mul A.u A.u) = A.zero (1 + 1) := by
    have := A.add_left_neg (A.mul A.u A.u)
    rw [← hw] at this
    exact this
  have h2 : HEq (A.mul A.uInv (A.mul A.u A.u)) A.u :=
    (assoc_heq _ _ _).symm.trans
      ((mul_heq (by omega) rfl (heq_of_eq A.uInv_mul_u) HEq.rfl).trans (one_mul_heq _))
  have hV : HEq (A.mul (A.mul A.uInv A.uInv) (A.mul A.u A.u)) A.one := by
    refine (assoc_heq _ _ _).trans ?_
    exact (mul_heq rfl (by omega) HEq.rfl h2).trans (heq_of_eq A.uInv_mul_u)
  have key : HEq (A.mul (A.mul x (A.mul A.uInv A.uInv)) (A.mul A.u A.u)) x :=
    (assoc_heq _ _ _).trans ((mul_heq rfl (by omega) HEq.rfl hV).trans (mul_one_heq x))
  have : HEq (A.add x x) (A.zero k) := by
    have e : k = k + (-1 + -1) + (1 + 1) := by omega
    refine (add_heq e key.symm key.symm).trans ?_
    rw [← A.left_distrib, hww, mul_zero']
    exact zero_heq (by omega)
  exact eq_of_heq this

theorem ring_part :
      (∀ (k : Int) (x : A.R k), A.add x x = A.zero k) ∧
      (∀ (k : Int),
        ∃ inv : A.R k → A.R 0,
          (∀ r, inv (laurentMap A k r) = r) ∧
          (∀ x, laurentMap A k (inv x) = x)) ∧
      (∀ (k : Int) (r s : A.R 0),
        laurentMap A k (A.add r s) = A.add (laurentMap A k r) (laurentMap A k s)) ∧
      (∀ (p q : Int) (r s : A.R 0),
        laurentMap A (p + q) (A.mul r s) = A.mul (laurentMap A p r) (laurentMap A q s)) := by
  refine ⟨char_two, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun x => cast (congrArg A.R (by omega : k + -k = 0)) (A.mul x (unitPow A (-k))), ?_, ?_⟩
    · intro r
      apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      refine (mul_heq (by omega) rfl (laurent_heq k r) HEq.rfl).trans ?_
      refine (assoc_heq _ _ _).trans ?_
      refine (mul_heq rfl rfl HEq.rfl (unitPow_add k (-k))).trans ?_
      exact mul_unitPow_zero (by omega) r
    · intro x
      apply eq_of_heq
      refine (laurent_heq k _).trans ?_
      refine (mul_heq (by omega) rfl (cast_heq _ _) HEq.rfl).trans ?_
      refine (assoc_heq _ _ _).trans ?_
      refine (mul_heq rfl rfl HEq.rfl (unitPow_add (-k) k)).trans ?_
      exact mul_unitPow_zero (by omega) x
  · intro k r s
    apply eq_of_heq
    refine (laurent_heq k _).trans ?_
    refine (comm_heq _ _ (koszul_zero_left k)).trans ?_
    rw [A.left_distrib]
    exact add_heq (by omega)
      ((comm_heq _ _ (koszul_zero_right k)).trans (laurent_heq k r).symm)
      ((comm_heq _ _ (koszul_zero_right k)).trans (laurent_heq k s).symm)
  · intro p q r s
    apply eq_of_heq
    refine (laurent_heq (p + q) _).trans ?_
    refine (assoc_heq _ _ _).trans ?_
    symm
    refine (mul_heq (by omega) (by omega) (laurent_heq p r) (laurent_heq q s)).trans ?_
    refine (assoc_heq _ _ _).trans ?_
    refine mul_heq rfl (by omega) HEq.rfl ?_
    refine (assoc_heq _ _ _).symm.trans ?_
    refine (mul_heq (by omega) rfl (comm_heq _ _ (koszul_zero_right p)) HEq.rfl).trans ?_
    refine (assoc_heq _ _ _).trans ?_
    exact mul_heq rfl (by omega) HEq.rfl (unitPow_add p q)

end OP

def F2 : OnePeriodicGradedCommRing where
  R := fun _ => Bool
  zero := fun _ => false
  one := true
  add := fun a b => xor a b
  neg := fun a => a
  mul := fun a b => a && b
  add_assoc := by intro k a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro k a; cases a <;> rfl
  add_comm := by intro k a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro k a; cases a <;> rfl
  one_mul := by intro q a; cases a <;> rfl
  mul_assoc := by intro p q r a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro p q a b; cases a <;> cases b <;> split <;> rfl
  left_distrib := by intro p q a b c; cases a <;> cases b <;> cases c <;> rfl
  u := true
  uInv := true
  u_mul_uInv := rfl
  uInv_mul_u := rfl

theorem F2_nontriv : F2.one ≠ F2.zero 0 := by
  show true ≠ false
  decide

end OMA.P_mo_368758

theorem OMA.solution : type_of% @OMA.S_mo_368758.main := by
  refine ⟨fun E => OMA.P_mo_368758.eh E, OMA.P_mo_368758.spec, OMA.P_mo_368758.cycl,
    fun A => OMA.P_mo_368758.ring_part, ⟨OMA.P_mo_368758.F2, OMA.P_mo_368758.F2_nontriv⟩⟩
