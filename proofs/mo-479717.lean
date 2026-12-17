import OMAStatements.S_mo_479717
import Mathlib

open OMA.S_mo_479717

namespace OMA.P_mo_479717

abbrev CR := OMA.S_mo_479717.CommRing

theorem add_zero' (R : CR) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem mul_zero' (R : CR) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
  simp only [R.add_neg, R.add_assoc] at h2
  rw [add_zero'] at h2
  exact h2.symm

def zsm (R : CR) : ℤ → R.Carrier → R.Carrier
  | Int.ofNat n, a => rnsmul R n a
  | Int.negSucc n, a => R.neg (rnsmul R (n+1) a)

instance instCR (R : CR) : _root_.CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  nsmul := rnsmul R
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => R.add_comm _ _
  zsmul := zsm R
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => R.add_comm _ _
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)
  add_comm := R.add_comm
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact mul_zero' R a
  mul_zero := mul_zero' R
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by
    show R.mul a R.one = a
    rw [R.mul_comm]; exact R.one_mul a
  mul_comm := R.mul_comm

abbrev M (R : CR) (n : ℕ) := Matrix (Fin n) (Fin n) R.Carrier

def toM {R : CR} {n : ℕ} (A : Mat R n) : M R n := A

def ofM {R : CR} {n : ℕ} (A : M R n) : Mat R n := A

theorem toM_ofM {R : CR} {n : ℕ} (A : M R n) : toM (ofM A) = A := rfl

theorem toM_inj {R : CR} {n : ℕ} {A B : Mat R n} (h : toM A = toM B) : A = B := h

theorem sumFin_eq (R : CR) : ∀ (n : ℕ) (f : Fin n → R.Carrier), sumFin R n f = ∑ i, f i
  | 0, f => by
    show R.zero = _
    rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n+1, f => by
    rw [sumFin, sumFin_eq R n, Fin.sum_univ_succ]
    rfl

theorem matMul_eq {R : CR} {n : ℕ} (A B : Mat R n) :
    toM (matMul A B) = toM A * toM B := by
  funext i j
  rw [Matrix.mul_apply]
  exact sumFin_eq R n _

theorem matAdd_eq {R : CR} {n : ℕ} (A B : Mat R n) :
    toM (matAdd A B) = toM A + toM B := rfl

theorem matId_eq (R : CR) (n : ℕ) : toM (matId R n) = (1 : M R n) := by
  funext i j
  rw [Matrix.one_apply]; rfl

theorem lieAct_eq {R : CR} {J : SqZeroIdeal R} {n : ℕ} (m : LieMat J n) (A : Mat R n) :
    toM (lieActMat m A) = toM A + toM m.mat * toM A := by
  unfold lieActMat; rw [matAdd_eq, matMul_eq]

theorem adMat_eq {R : CR} {J : SqZeroIdeal R} {n : ℕ} (A : GLMat R n) (m : LieMat J n) :
    toM (adMat A m) = toM A.mat * toM m.mat * toM A.inv := by
  unfold adMat; rw [matMul_eq, matMul_eq]

theorem lieAdd_mat {R : CR} {J : SqZeroIdeal R} {n : ℕ} (m₁ m₂ : LieMat J n) :
    toM (lieAdd m₁ m₂).mat = toM m₁.mat + toM m₂.mat := rfl

theorem gl_mul_inv {R : CR} {n : ℕ} (A : GLMat R n) : toM A.mat * toM A.inv = 1 := by
  have h := congrArg toM A.mul_inv
  rw [matMul_eq, matId_eq] at h
  exact h

theorem gl_inv_mul {R : CR} {n : ℕ} (A : GLMat R n) : toM A.inv * toM A.mat = 1 := by
  have h := congrArg toM A.inv_mul
  rw [matMul_eq, matId_eq] at h
  exact h

def isJ {R : CR} (J : SqZeroIdeal R) {n : ℕ} (X : M R n) : Prop := ∀ i j, J.mem (X i j)

theorem sum_mem {R : CR} (J : SqZeroIdeal R) {n : ℕ} (f : Fin n → R.Carrier)
    (h : ∀ k, J.mem (f k)) : J.mem (∑ k, f k) := by
  apply Finset.sum_induction _ J.mem (fun a b ha hb => J.add_mem ha hb) J.zero_mem
  intro k _; exact h k

theorem isJ_mul_left {R : CR} (J : SqZeroIdeal R) {n : ℕ} (X Y : M R n) (h : isJ J Y) :
    isJ J (X * Y) := by
  intro i j; rw [Matrix.mul_apply]
  exact sum_mem J _ (fun k => J.mul_mem_left (X i k) (h k j))

theorem isJ_mul_right {R : CR} (J : SqZeroIdeal R) {n : ℕ} (Y X : M R n) (h : isJ J Y) :
    isJ J (Y * X) := by
  intro i j; rw [Matrix.mul_apply]
  refine sum_mem J _ (fun k => ?_)
  rw [mul_comm]; exact J.mul_mem_left (X k j) (h i k)

theorem isJ_mul_zero {R : CR} (J : SqZeroIdeal R) {n : ℕ} (X Y : M R n) (hX : isJ J X)
    (hY : isJ J Y) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero (fun k _ => J.sq_zero (hX i k) (hY k j))

theorem isJ_neg {R : CR} (J : SqZeroIdeal R) {n : ℕ} (X : M R n) (h : isJ J X) : isJ J (-X) := by
  intro i j; rw [Matrix.neg_apply]; exact J.neg_mem (h i j)

theorem isJ_sub {R : CR} (J : SqZeroIdeal R) {n : ℕ} (A B : Mat R n) (h : MatCong J A B) :
    isJ J (toM A - toM B) := by
  intro i j; rw [Matrix.sub_apply, sub_eq_add_neg]; exact h i j

theorem rpow_eq (R : CR) (a : R.Carrier) : ∀ k, rpow R a k = a ^ k
  | 0 => (pow_zero a).symm
  | k+1 => by rw [pow_succ', ← rpow_eq R a k]; rfl

theorem rnsmul_eq (R : CR) (a : R.Carrier) : ∀ k, rnsmul R k a = k • a
  | 0 => (zero_nsmul a).symm
  | k+1 => rfl

theorem binom (R : CR) (x c : R.Carrier) (hc : c * c = 0) :
    ∀ k : ℕ, (x + c) ^ (k+1) = x ^ (k+1) + ((k : R.Carrier) + 1) * x ^ k * c
  | 0 => by simp
  | k+1 => by
    rw [pow_succ (x + c), binom R x c hc k]
    push_cast
    linear_combination ((k : R.Carrier) + 1) * x ^ k * hc

/-! The ring F_2[pi, eps]/(pi^2, eps^2): (a, b, c, d) = a + b pi + c eps + d pi eps. -/

abbrev B4 := Bool × Bool × Bool × Bool

def badd (x y : B4) : B4 :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2.1 y.2.2.1, xor x.2.2.2 y.2.2.2)

def bmul (x y : B4) : B4 :=
  (x.1 && y.1, xor (x.1 && y.2.1) (x.2.1 && y.1), xor (x.1 && y.2.2.1) (x.2.2.1 && y.1),
    xor (xor (x.1 && y.2.2.2) (x.2.2.2 && y.1)) (xor (x.2.1 && y.2.2.1) (x.2.2.1 && y.2.1)))

def bzero : B4 := (false, false, false, false)
def bone : B4 := (true, false, false, false)

abbrev R16 : CR where
  Carrier := B4
  zero := bzero
  one := bone
  add := badd
  neg := id
  mul := bmul
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  add_comm := by decide
  mul_assoc := by decide +kernel
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide +kernel

abbrev J16 : SqZeroIdeal R16 where
  mem := fun x => x.1 = false ∧ x.2.2.1 = false
  zero_mem := by decide
  add_mem := by
    have h : ∀ a b : B4, (a.1 = false ∧ a.2.2.1 = false) → (b.1 = false ∧ b.2.2.1 = false) →
        ((badd a b).1 = false ∧ (badd a b).2.2.1 = false) := by decide
    intro a b ha hb; exact h a b ha hb
  neg_mem := by intro a ha; exact ha
  mul_mem_left := by
    have h : ∀ r a : B4, (a.1 = false ∧ a.2.2.1 = false) →
        ((bmul r a).1 = false ∧ (bmul r a).2.2.1 = false) := by decide
    intro r a ha; exact h r a ha
  sq_zero := by
    have h : ∀ a b : B4, (a.1 = false ∧ a.2.2.1 = false) → (b.1 = false ∧ b.2.2.1 = false) →
        bmul a b = bzero := by decide
    intro a b ha hb; exact h a b ha hb

theorem neB {a b : B4} (h : decide (a = b) = false) : a ≠ b := of_decide_eq_false h

def pi16 : B4 := (false, true, false, false)
def eps16 : B4 := (false, false, true, false)

def matA : Mat R16 2 := fun i j => if i = 1 ∧ j = 0 then bzero else bone
def matI : Mat R16 2 := matId R16 2

def glA : GLMat R16 2 where
  mat := matA
  inv := matA
  mul_inv := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  inv_mul := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl

def glI : GLMat R16 2 where
  mat := matI
  inv := matI
  mul_inv := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  inv_mul := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl

def mPrime : LieMat J16 2 where
  mat := fun i j => if i = 1 ∧ j = 0 then pi16 else bzero
  entries_mem := by
    intro i j; revert i j; decide

end OMA.P_mo_479717

open OMA.P_mo_479717

theorem OMA.solution : type_of% @OMA.S_mo_479717.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R J n
    have hc : ∀ (m : LieMat J n) (A : Mat R n), MatCong J (lieActMat m A) A := by
      intro m A i j
      have e : lieActMat m A i j = (toM A + toM m.mat * toM A) i j :=
        congrFun (congrFun (lieAct_eq m A) i) j
      rw [e]
      have h : (toM A + toM m.mat * toM A) i j + -(toM A i j) = (toM m.mat * toM A) i j := by
        rw [Matrix.add_apply]; abel
      show J.mem ((toM A + toM m.mat * toM A) i j + -(toM A i j))
      rw [h]
      exact isJ_mul_right J _ _ m.entries_mem i j
    refine ⟨?_, ?_, hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro A
      apply toM_inj
      rw [lieAct_eq]
      show toM A + (0 : M R n) * toM A = toM A
      rw [Matrix.zero_mul, add_zero]
    · intro m₁ m₂ A
      apply toM_inj
      simp only [lieAct_eq, lieAdd_mat]
      have h12 : toM m₁.mat * toM m₂.mat = 0 :=
        isJ_mul_zero J _ _ m₁.entries_mem m₂.entries_mem
      simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, h12, Matrix.zero_mul]
      abel
    · intro m A
      refine ⟨ofM (toM A.inv - toM A.inv * toM m.mat), ?_, ?_⟩
      · apply toM_inj
        rw [matMul_eq, lieAct_eq, matId_eq, toM_ofM]
        have hAi := gl_mul_inv A
        have hAi' : ∀ X : M R n, toM A.mat * (toM A.inv * X) = X := by
          intro X; rw [← Matrix.mul_assoc, hAi, Matrix.one_mul]
        have mm : toM m.mat * toM m.mat = 0 :=
          isJ_mul_zero J _ _ m.entries_mem m.entries_mem
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, hAi, hAi', mm,
          Matrix.mul_one, Matrix.one_mul]
        abel
      · apply toM_inj
        rw [matMul_eq, lieAct_eq, matId_eq, toM_ofM]
        have hiA := gl_inv_mul A
        have mm : ∀ X : M R n, toM m.mat * (toM m.mat * X) = 0 := by
          intro X
          rw [← Matrix.mul_assoc, isJ_mul_zero J (toM m.mat) (toM m.mat) m.entries_mem m.entries_mem,
            Matrix.zero_mul]
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, hiA, mm, Matrix.mul_zero,
          Matrix.mul_one, Matrix.one_mul]
        abel
    · intro A m i j
      have e : adMat A m i j = (toM A.mat * toM m.mat * toM A.inv) i j :=
        congrFun (congrFun (adMat_eq A m) i) j
      rw [e]
      exact isJ_mul_right J _ _ (isJ_mul_left J _ _ m.entries_mem) i j
    · intro A B m hAB
      apply toM_inj
      rw [adMat_eq, adMat_eq]
      have hD : isJ J (toM A.mat - toM B.mat) := isJ_sub J _ _ hAB
      have hBi := gl_mul_inv B
      have hiA := gl_inv_mul A
      have hdiff : toM A.inv - toM B.inv = toM A.inv * (toM B.mat - toM A.mat) * toM B.inv := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBi, Matrix.mul_one,
          hiA, Matrix.one_mul]
      have hBA : toM B.mat - toM A.mat = -(toM A.mat - toM B.mat) := (neg_sub _ _).symm
      have hD' : isJ J (toM A.inv - toM B.inv) := by
        rw [hdiff, hBA]
        exact isJ_mul_right J _ _ (isJ_mul_left J _ _ (isJ_neg J _ hD))
      calc toM A.mat * toM m.mat * toM A.inv
          = (toM B.mat + (toM A.mat - toM B.mat)) * toM m.mat *
              (toM B.inv + (toM A.inv - toM B.inv)) := by
            rw [show toM B.mat + (toM A.mat - toM B.mat) = toM A.mat by abel,
              show toM B.inv + (toM A.inv - toM B.inv) = toM A.inv by abel]
        _ = toM B.mat * toM m.mat * toM B.inv := by
            rw [Matrix.add_mul, isJ_mul_zero J (toM A.mat - toM B.mat) (toM m.mat) hD m.entries_mem, add_zero, Matrix.mul_add,
              Matrix.mul_assoc (toM B.mat) (toM m.mat) (toM A.inv - toM B.inv),
              isJ_mul_zero J (toM m.mat) (toM A.inv - toM B.inv) m.entries_mem hD', Matrix.mul_zero, add_zero]
    · intro A B m AB hAB
      apply toM_inj
      rw [adMat_eq, matMul_eq, matMul_eq, adMat_eq]
      have hAB' : toM AB.mat = toM A.mat * toM B.mat := by
        rw [hAB, matMul_eq]
      have hprod : toM AB.mat * (toM B.inv * toM A.inv) = 1 := by
        rw [hAB', Matrix.mul_assoc, ← Matrix.mul_assoc (toM B.mat), gl_mul_inv B,
          Matrix.one_mul, gl_mul_inv A]
      have hinv : toM AB.inv = toM B.inv * toM A.inv := by
        calc toM AB.inv = toM AB.inv * (toM AB.mat * (toM B.inv * toM A.inv)) := by
              rw [hprod, Matrix.mul_one]
          _ = (toM AB.inv * toM AB.mat) * (toM B.inv * toM A.inv) :=
              (Matrix.mul_assoc _ _ _).symm
          _ = toM B.inv * toM A.inv := by rw [gl_inv_mul AB, Matrix.one_mul]
      rw [hinv, hAB']
      simp only [Matrix.mul_assoc]
    · intro E hE A B m m'
      dsimp only
      rw [hE (lieActMat m A.mat) A.mat (lieActMat m' B.mat) B.mat (hc m A.mat) (hc m' B.mat)]
      apply toM_inj
      simp only [matAdd_eq, matMul_eq, lieAct_eq, adMat_eq]
      have hE0 : isJ J (toM (E A.mat B.mat).mat) := (E A.mat B.mat).entries_mem
      have z1 : toM m.mat * (toM A.mat * (toM m'.mat * toM B.mat)) = 0 :=
        isJ_mul_zero J _ _ m.entries_mem (isJ_mul_left J _ _ (isJ_mul_right J _ _ m'.entries_mem))
      have z2 : toM m.mat * toM (E A.mat B.mat).mat = 0 :=
        isJ_mul_zero J _ _ m.entries_mem hE0
      have z3 : toM m'.mat * (toM A.inv * toM (E A.mat B.mat).mat) = 0 :=
        isJ_mul_zero J _ _ m'.entries_mem (isJ_mul_left J _ _ hE0)
      have k1 : toM A.inv * (toM A.mat * toM B.mat) = toM B.mat := by
        rw [← Matrix.mul_assoc, gl_inv_mul A, Matrix.one_mul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, z1, z2, z3, k1,
        Matrix.mul_zero, add_zero]
      abel
  · intro R J p hp hchar
    refine ⟨?_, ?_, ?_⟩
    · intro m x hx
      unfold IsAlphaP at *
      rw [rpow_eq] at hx ⊢
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have hx' : x ^ (q + 1) = 0 := hx
      have hcc : m.valT * m.valT = 0 := J.sq_zero m.valT_mem m.valT_mem
      have hcast : ((q + 1 : ℕ) : R.Carrier) = 0 := by
        rw [← nsmul_one, ← rnsmul_eq]; exact hchar
      have hcast' : (q : R.Carrier) + 1 = 0 := by exact_mod_cast hcast
      show (x + m.valT) ^ (q + 1) = 0
      rw [binom R x m.valT hcc q, hx', hcast']
      simp
    · intro m₁ m₂ x
      show (x + m₂.valT) + m₁.valT = x + (m₁.valT + m₂.valT)
      abel
    · intro m m' x x'
      show (x + m.valT) + (x' + m'.valT) = (x + x') + (m.valT + m'.valT)
      abel
  · refine ⟨R16, J16, bzero, eps16, ⟨pi16, ⟨rfl, rfl⟩⟩, ⟨bzero, ⟨rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · exact neB rfl
  · refine ⟨R16, J16, glA, glI, lieZero J16 2, mPrime, ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    exact neB rfl h00
