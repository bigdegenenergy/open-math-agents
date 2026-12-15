import OMAStatements.S_mo_118124
import Mathlib

open OMA.S_mo_118124

namespace OMA.P_mo_118124

theorem transport {G : Type} {grp : Elem2Grp G} (A : BigradedCommAlg grp)
    {l r l' r' : G} (hl : l = l') (hr : r = r') (a : Int) (x : A.carrier l r) :
    Eq.rec (motive := fun k _ => A.carrier k r')
      (Eq.rec (motive := fun k _ => A.carrier l k) (A.smul a x) hr) hl =
    A.smul a (Eq.rec (motive := fun k _ => A.carrier k r')
      (Eq.rec (motive := fun k _ => A.carrier l k) x hr) hl) := by
  cases hl
  cases hr
  rfl

theorem sign_sq {G : Type} {grp : Elem2Grp G} (s : SignCocycle grp) (i j : G) :
    s.val i j * s.val i j = 1 := by
  rcases s.is_sign i j with h | h <;> rw [h] <;> decide

theorem xor_add {n k : Nat} (h : k ≤ n) (f g : Fin n → Bool) :
    boolXorAux k n h (fun i => xor (f i) (g i)) =
      xor (boolXorAux k n h f) (boolXorAux k n h g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boolXorAux, ih]
    generalize boolXorAux k n (Nat.le_of_succ_le h) f = a
    generalize boolXorAux k n (Nat.le_of_succ_le h) g = b
    generalize f ⟨k,h⟩ = c
    generalize g ⟨k,h⟩ = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem xor_single {n k : Nat} (h : k ≤ n) (q : Fin n) (b : Bool) :
    boolXorAux k n h (fun i => if i = q then b else false) =
      if q.val < k then b else false := by
  induction k with
  | zero => simp [boolXorAux]
  | succ k ih =>
    rw [boolXorAux, ih]
    by_cases he : (⟨k,h⟩ : Fin n) = q
    · have hv : q.val = k := (congrArg Fin.val he).symm
      simp [he, hv]
    · have hv : q.val ≠ k := fun e => he (Fin.ext e.symm)
      have ht : q.val < k + 1 ↔ q.val < k := by omega
      simp [he, ht]

theorem form_left (n : Nat) (u v x : BoolVec n) :
    upperForm n (boolVecAdd u v) x = xor (upperForm n u x) (upperForm n v x) := by
  unfold upperForm boolXorSum
  rw [← xor_add]
  congr 1
  funext i
  rw [← xor_add]
  congr 1
  funext j
  unfold boolVecAdd
  cases decide (i.val < j.val) <;> cases u i <;> cases v i <;> cases x j <;> rfl

theorem form_right (n : Nat) (u v x : BoolVec n) :
    upperForm n x (boolVecAdd u v) = xor (upperForm n x u) (upperForm n x v) := by
  unfold upperForm boolXorSum
  rw [← xor_add]
  congr 1
  funext i
  rw [← xor_add]
  congr 1
  funext j
  unfold boolVecAdd
  cases decide (i.val < j.val) <;> cases u j <;> cases v j <;> cases x i <;> rfl

theorem sign_left (n : Nat) (u v x : BoolVec n) :
    upperSign n (boolVecAdd u v) x = upperSign n u x * upperSign n v x := by
  unfold upperSign
  rw [form_left]
  cases upperForm n u x <;> cases upperForm n v x <;> decide

theorem sign_right (n : Nat) (u v x : BoolVec n) :
    upperSign n x (boolVecAdd u v) = upperSign n x u * upperSign n x v := by
  unfold upperSign
  rw [form_right]
  cases upperForm n x u <;> cases upperForm n x v <;> decide

theorem form_basis {n : Nat} (i j : Fin n) :
    upperForm n (boolBasis i) (boolBasis j) = decide (i.val < j.val) := by
  unfold upperForm boolXorSum
  have hin (a : Fin n) :
      (fun b : Fin n => decide (a.val < b.val) && boolBasis i a && boolBasis j b) =
        fun b => if b = j then (decide (a.val < j.val) && boolBasis i a) else false := by
    funext b
    by_cases e : b = j <;> simp [boolBasis, e]
  simp only [hin, xor_single, Fin.isLt, if_true]
  have hout : (fun a : Fin n => decide (a.val < j.val) && boolBasis i a) =
      fun a => if a = i then decide (i.val < j.val) else false := by
    funext a
    by_cases e : a = i <;> simp [boolBasis, e]
  rw [hout, xor_single, if_pos i.isLt]

def sigma (n : Nat) : SignCocycle (boolVecGrp n) where
  val := upperSign n
  is_sign := by intros; unfold upperSign; split <;> simp
  norm_left := by
    intro g
    have h := sign_left n (boolVecGrp n).zero (boolVecGrp n).zero g
    have hz := (boolVecGrp n).add_self (boolVecGrp n).zero
    change boolVecAdd (boolVecGrp n).zero (boolVecGrp n).zero = (boolVecGrp n).zero at hz
    rw [hz] at h
    unfold upperSign at *
    split at h <;> simp_all
  norm_right := by
    intro g
    have h := sign_right n (boolVecGrp n).zero (boolVecGrp n).zero g
    have hz := (boolVecGrp n).add_self (boolVecGrp n).zero
    change boolVecAdd (boolVecGrp n).zero (boolVecGrp n).zero = (boolVecGrp n).zero at hz
    rw [hz] at h
    unfold upperSign at *
    split at h <;> simp_all
  cocycle := by
    intros
    change _ * upperSign n (boolVecAdd _ _) _ = _ * upperSign n _ (boolVecAdd _ _)
    rw [sign_left, sign_right]
    ring

theorem basis_sq {n : Nat} (i : Fin n) : upperSign n (boolBasis i) (boolBasis i) = 1 := by
  simp [upperSign, form_basis]

theorem basis_swap {n : Nat} {i j : Fin n} (h : i ≠ j) :
    upperSign n (boolBasis i) (boolBasis j) = -upperSign n (boolBasis j) (boolBasis i) := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hv with h' | h' <;> simp [upperSign, form_basis, h', not_lt_of_gt h']

theorem gen_mul {n : Nat} (g : Mat n) (i j k l : Fin n) (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (univOminus1Gen g i j) (univOminus1Gen g k l) f x =
      (g i j * g k l) * (upperSign n (boolBasis k) (boolBasis i) *
        (upperSign n (boolBasis j) (boolBasis l) *
          regComp (leftTwistedReg n (boolVecAdd (boolBasis i) (boolBasis k)))
            (rightTwistedReg n (boolVecAdd (boolBasis j) (boolBasis l))) f x)) := by
  have hs (u v w z : BoolVec n) :
      boolVecAdd (boolVecAdd w (boolVecAdd (boolVecAdd u x) v)) z =
        boolVecAdd (boolVecAdd (boolVecAdd u w) x) (boolVecAdd v z) := by
    let a := boolVecGrp n
    change a.add (a.add w (a.add (a.add u x) v)) z = a.add (a.add (a.add u w) x) (a.add v z)
    simp only [← a.add_assoc, a.add_comm w u]
  simp only [univOminus1Gen, regSmul, regComp, leftTwistedReg, rightTwistedReg, hs, sign_left, sign_right]
  ring

theorem sum_mul_aux {n k : Nat} (h : k ≤ n) (f : Fin n → Int) (a : Int) :
    intSumAux k n h (fun i => f i * a) = intSumAux k n h f * a := by
  induction k with
  | zero => simp [intSumAux]
  | succ k ih => simp only [intSumAux, ih, add_mul]

theorem zero_ops {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (leftTwistedReg n (boolVecGrp n).zero)
      (rightTwistedReg n (boolVecGrp n).zero) f x = f x := by
  change (sigma n).val (boolVecGrp n).zero x *
    ((sigma n).val ((boolVecGrp n).add (boolVecGrp n).zero x) (boolVecGrp n).zero *
      f ((boolVecGrp n).add ((boolVecGrp n).add (boolVecGrp n).zero x) (boolVecGrp n).zero)) = f x
  simp [(sigma n).norm_left, (sigma n).norm_right, (boolVecGrp n).zero_add, (boolVecGrp n).add_comm x (boolVecGrp n).zero]

theorem basis_add_self {n : Nat} (i : Fin n) :
    boolVecAdd (boolBasis i) (boolBasis i) = (boolVecGrp n).zero :=
  (boolVecGrp n).add_self _

theorem vec_comm {n : Nat} (u v : BoolVec n) :
    boolVecAdd u v = boolVecAdd v u := (boolVecGrp n).add_comm _ _

def q (i j : Fin 3) : Mat 4 := matMul (quatL i) (quatR j)

theorem qmul (g : Mat 3) (i j k l : Fin 3) (r c : Fin 4) :
    matMul (banicaBichonGen g i j) (banicaBichonGen g k l) r c =
      matMul (q i j) (q k l) r c * (g i j * g k l) := by
  change intSum (fun a => (g i j * q i j r a) * (g k l * q k l a c)) = _
  unfold matMul intSum
  rw [← sum_mul_aux]
  congr 1
  funext a
  ring

def finAll {n : Nat} {P : Fin n → Prop} (d : ∀ i, Decidable (P i)) : Decidable (∀ i, P i) :=
  @Nat.decidableForallFin n P d

theorem qcomm1 : ∀ (i j l : Fin 3) (r c : Fin 4), j ≠ l →
    matMul (q i j) (q i l) r c = -matMul (q i l) (q i j) r c :=
  @of_decide_eq_true _ (finAll (fun j => finAll (fun l => finAll (fun r => finAll (fun c => inferInstance))))) rfl

theorem qcomm2 : ∀ (i j k : Fin 3) (r c : Fin 4), i ≠ k →
    matMul (q i j) (q k j) r c = -matMul (q k j) (q i j) r c :=
  @of_decide_eq_true _ (finAll (fun j => finAll (fun k => finAll (fun r => finAll (fun c => inferInstance))))) rfl

theorem qcomm3 : ∀ (i j k l : Fin 3) (r c : Fin 4), i ≠ k → j ≠ l →
    matMul (q i j) (q k l) r c = matMul (q k l) (q i j) r c :=
  @of_decide_eq_true _ (finAll (fun j => finAll (fun k => finAll (fun l => finAll (fun r => finAll (fun c => inferInstance)))))) rfl

theorem qrow : ∀ (i j k : Fin 3) (r c : Fin 4),
    matMul (q i k) (q j k) r c = matMul (q i 0) (q j 0) r c :=
  @of_decide_eq_true _ (finAll (fun j => finAll (fun k => finAll (fun r => finAll (fun c => inferInstance))))) rfl

theorem qcol : ∀ (i j k : Fin 3) (r c : Fin 4),
    matMul (q k i) (q k j) r c = matMul (q 0 i) (q 0 j) r c :=
  @of_decide_eq_true _ (finAll (fun j => finAll (fun k => finAll (fun r => finAll (fun c => inferInstance))))) rfl

theorem qdiag : ∀ (i j : Fin 3) (r c : Fin 4),
    matMul (q i j) (q i j) r c = matId 4 r c :=
  @of_decide_eq_true _ (finAll (fun j => finAll (fun r => finAll (fun c => inferInstance)))) rfl

theorem qsum (a : Fin 3 → Int) (b : Int) :
    intSum (fun k => b * a k) = intSum a * b := by
  simpa only [intSum, mul_comm b] using sum_mul_aux (Nat.le_refl 3) a b

end OMA.P_mo_118124

open OMA.P_mo_118124

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_118124.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G grp s A
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l r i j k m x y z
      simp only [doiTakeuchiMul, A.mul_smul_left, A.mul_smul_right, A.smul_mul_assoc]
      let b := s.val l (grp.add i k) * s.val r (grp.add j m) * (s.val i k * s.val j m)
      refine (show _ = A.smul b (A.mul (A.mul x y) z) from ?_).trans ?_
      · apply congrArg (fun a => A.smul a _)
        dsimp only [b]
        calc
          _ = (s.val l i * s.val (grp.add l i) k) * (s.val r j * s.val (grp.add r j) m) := by ring
          _ = _ := by rw [s.cocycle, s.cocycle]; ring
      · exact (congrArg (A.smul b) (A.mul_assoc x y z)).trans
          (transport A (grp.add_assoc l i k).symm (grp.add_assoc r j m).symm b (A.mul x (A.mul y z))).symm
    · intro l r x
      simp [doiTakeuchiMul, s.norm_left, s.norm_right, A.smul_one, A.one_mul, A.mul_one]
    · intro l i k m r j
      unfold comulTwistFactor
      calc
        _ = (s.val k m * s.val k m) * (s.val l i * s.val r j) := by ring
        _ = _ := by rw [sign_sq, one_mul]
    · intro l r i j x y
      simp only [doiTakeuchiMul, A.smul_mul_assoc, altBichar]
      let b := s.val l i * s.val i l * (s.val r j * s.val j r) * (s.val i l * s.val j r)
      refine (show _ = A.smul b (A.mul x y) from ?_).trans ?_
      · apply congrArg (fun a => A.smul a _)
        dsimp only [b]
        calc
          _ = (s.val i l * s.val i l) * (s.val j r * s.val j r) * (s.val l i * s.val r j) := by
            rw [sign_sq, sign_sq]; simp
          _ = _ := by ring
      · exact (congrArg (A.smul b) (A.mul_comm x y)).trans
          (transport A (grp.add_comm i l) (grp.add_comm j r) b (A.mul y x)).symm
  · intro a b c d
    dsimp only [zakModel]
    repeat' apply And.intro
    all_goals
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matNeg, matAdd, matSmul, matId, zakEA, zakEB, intSum, intSumAux] <;> ring
  · intro a b c d h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [matAdd, matSmul, matMul, matId, matZero, zakEA, zakEB, intSum, intSumAux] at h00 h01 h10 h11
    omega
  · intro g i j k l
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl h
      funext r c
      simp only [matNeg, qmul, qcomm1 i j l r c h]
      ring
    · rintro h rfl
      funext r c
      simp only [matNeg, qmul, qcomm2 i j k r c h]
      ring
    · intro h h'
      funext r c
      simp only [qmul, qcomm3 i j k l r c h h']
      ring
  · intro g hg
    constructor <;> intro i j <;> funext r c
    · rw [show (fun k : Fin 3 => matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c) =
          (fun k => matMul (q i 0) (q j 0) r c * (g i k * g j k)) by
            funext k; rw [qmul, qrow]]
      rw [qsum, hg.1 i j]
      by_cases e : i = j
      · subst j
        simp [qdiag]
      · simp [e, matZero]
    · rw [show (fun k : Fin 3 => matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c) =
          (fun k => matMul (q 0 i) (q 0 j) r c * (g k i * g k j)) by
            funext k; rw [qmul, qcol]]
      rw [qsum, hg.2 i j]
      by_cases e : i = j
      · subst j
        simp [qdiag]
      · simp [e, matZero]
  · intro a h i j
    have hh (r c : Fin 4) := congrFun (congrFun h r) c
    have h00 := hh 0 0
    have h11 := hh 1 1
    have h22 := hh 2 2
    have h01 := hh 0 1
    have h23 := hh 2 3
    have h02 := hh 0 2
    have h13 := hh 1 3
    have h03 := hh 0 3
    have h12 := hh 1 2
    have e00 : (-1 * a 0 0) + (-1 * a 1 1) + (-1 * a 2 2) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h00
    have e11 : (-1 * a 0 0) + (1 * a 1 1) + (1 * a 2 2) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h11
    have e22 : (1 * a 0 0) + (-1 * a 1 1) + (1 * a 2 2) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h22
    have e01 : (1 * a 1 2) + (-1 * a 2 1) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h01
    have e23 : (-1 * a 1 2) + (-1 * a 2 1) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h23
    have e02 : (-1 * a 0 2) + (1 * a 2 0) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h02
    have e13 : (-1 * a 0 2) + (-1 * a 2 0) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h13
    have e03 : (1 * a 0 1) + (-1 * a 1 0) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h03
    have e12 : (-1 * a 0 1) + (-1 * a 1 0) = 0 := by
      simpa [matMul, matZero, quatL, quatR, intSum, intSumAux] using h12
    fin_cases i <;> fin_cases j
    all_goals first
      | change a 0 0 = 0; omega
      | change a 0 1 = 0; omega
      | change a 0 2 = 0; omega
      | change a 1 0 = 0; omega
      | change a 1 1 = 0; omega
      | change a 1 2 = 0; omega
      | change a 2 0 = 0; omega
      | change a 2 1 = 0; omega
      | change a 2 2 = 0; omega
  · intro n hn
    refine ⟨sigma n, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [altBichar, sigma, upperSign, form_basis, decide_eq_true_eq]
      by_cases h : i = j
      · subst j
        simp
      · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
        rcases lt_or_gt_of_ne hv with h' | h' <;> simp [h, h', not_lt_of_gt h']
    · intro u v
      refine ⟨?_, ?_, ?_⟩ <;> funext f x
      all_goals
        simp only [regComp, regSmul, leftTwistedReg, rightTwistedReg, sigma, sign_left, sign_right]
      · rw [show boolVecAdd v (boolVecAdd u x) = boolVecAdd (boolVecAdd u v) x by
              exact ((boolVecGrp n).add_assoc v u x).symm.trans
                (congrArg (fun a => (boolVecGrp n).add a x) ((boolVecGrp n).add_comm v u))]
        ring
      · rw [show boolVecAdd (boolVecAdd x u) v = boolVecAdd x (boolVecAdd u v) from
              (boolVecGrp n).add_assoc x u v]
        ring
      · rw [show boolVecAdd (boolVecAdd u x) v = boolVecAdd u (boolVecAdd x v) from
              (boolVecGrp n).add_assoc u x v]
        ring
    · intro g i j k l
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl h
        funext f x
        rw [regNeg, gen_mul, gen_mul, basis_swap h, vec_comm (boolBasis j) (boolBasis l)]
        ring
      · rintro h rfl
        funext f x
        rw [regNeg, gen_mul, gen_mul, basis_swap h, vec_comm (boolBasis i) (boolBasis k)]
        ring
      · intro h h'
        funext f x
        rw [gen_mul, gen_mul, basis_swap h, basis_swap h',
          vec_comm (boolBasis i) (boolBasis k), vec_comm (boolBasis j) (boolBasis l)]
        ring
    · intro g h
      constructor <;> intro i j <;> funext f x
      · have hh := h.1 i j
        simp only [regSum, gen_mul, basis_sq, one_mul, basis_add_self, intSum, sum_mul_aux] at hh ⊢
        rw [hh]
        by_cases e : i = j
        · subst j
          simp [basis_sq, basis_add_self, zero_ops, regId]
        · simp [e, regSmul]
      · have hh := h.2 i j
        simp only [regSum, gen_mul, basis_sq, one_mul, basis_add_self, intSum, sum_mul_aux] at hh ⊢
        rw [hh]
        by_cases e : i = j
        · subst j
          simp [basis_sq, basis_add_self, zero_ops, regId]
        · simp [e, regSmul]
    · intro i j h
      have hh := congrFun (congrFun h (fun _ => 1)) (boolVecGrp n).zero
      simp only [regComp, regSmul, regId, leftTwistedReg, rightTwistedReg, mul_one, zero_mul] at hh
      exact (mul_ne_zero (by unfold upperSign; split <;> decide) (by unfold upperSign; split <;> decide)) hh
