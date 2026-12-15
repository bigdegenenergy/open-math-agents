import OMAStatements.S_mo_331858
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_331858
open scoped BigOperators

namespace OMA.P_mo_331858

variable {R : Type*} [CommRing R]

lemma kahler :
    opComm (kahlerH (R := R)) kahlerL = (fun x s => 2 * kahlerL x s) ∧
    opComm (kahlerH (R := R)) kahlerLam = (fun x s => -(2 * kahlerLam x s)) ∧
    opComm (kahlerL (R := R)) kahlerLam = kahlerH ∧
    (∀ c0 c1 c2 : R,
      (∀ x : Fin 4 → R, ∀ s : Fin 4,
        c0 * kahlerL x s + c1 * kahlerLam x s + c2 * kahlerH x s = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x s
    fin_cases s <;> simp [opComm, kahlerH, kahlerL] <;> ring
  · funext x s
    fin_cases s <;> simp [opComm, kahlerH, kahlerLam] <;> ring
  · funext x s
    fin_cases s <;> simp [opComm, kahlerH, kahlerL, kahlerLam]
  · intro c0 c1 c2 h
    exact ⟨by simpa [kahlerL, kahlerLam, kahlerH] using h (fun i => if i = 0 then 1 else 0) 3,
      by simpa [kahlerL, kahlerLam, kahlerH] using h (fun i => if i = 3 then 1 else 0) 0,
      by simpa [kahlerL, kahlerLam, kahlerH] using
        h (fun i => if i = 0 then 1 else 0) 0⟩

set_option maxHeartbeats 400000 in
lemma wedge (a b : Fin 4) (x : Fin 16 → R) :
    hkWedge a (hkWedge b x) + hkWedge b (hkWedge a x) = 0 := by
  funext s
  fin_cases a <;> fin_cases b <;> fin_cases s <;>
    norm_num [Pi.add_apply, Pi.zero_apply, hkWedge]

lemma finLit {n k : ℕ} [NeZero n] (h : k < n) :
    (⟨k, h⟩ : Fin n) = Fin.ofNat n k := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt h).symm

lemma sum5 (f : Fin 5 → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

lemma sum10 (f : Fin 10 → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

def evalSo41 (v : Fin 10 → R) (i j : Fin 5) : R :=
  match 5 * i.val + j.val with
  | 1 => 2 * v 7
  | 2 => -(2 * v 9)
  | 3 => v 3 - v 0
  | 4 => v 0 + v 3
  | 5 => -(2 * v 7)
  | 7 => 2 * v 8
  | 8 => v 4 - v 1
  | 9 => v 1 + v 4
  | 10 => 2 * v 9
  | 11 => -(2 * v 8)
  | 13 => v 5 - v 2
  | 14 => v 2 + v 5
  | 15 => v 0 - v 3
  | 16 => v 1 - v 4
  | 17 => v 2 - v 5
  | 19 => 2 * v 6
  | 20 => v 0 + v 3
  | 21 => v 1 + v 4
  | 22 => v 2 + v 5
  | 23 => 2 * v 6
  | _ => 0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma evalSo41_eq (v : Fin 10 → R) (i j : Fin 5) :
    so41Lin v i j = evalSo41 v i j := by
  fin_cases i <;> fin_cases j <;> simp only [so41Lin, sum10] <;>
    norm_num [so41Gen, llvL, llvLam, llvH, llvK, boostMat, rotMat,
      evalSo41] <;> norm_num [Fin.ext_iff] <;> ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma finiteMatrix (u v : Fin 10 → R) :
    (matMul (matTranspose (so41Lin v)) (lorentzEta 3) +
      matMul (lorentzEta 3) (so41Lin v) = 0) ∧
    so41Lin (so41Bracket u v) = matComm (so41Lin u) (so41Lin v) := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [matComm, matMul, matTranspose, sum5, Pi.add_apply, Pi.zero_apply, evalSo41_eq] <;>
    norm_num [evalSo41, so41Bracket, lorentzEta] <;>
    norm_num [Fin.ext_iff] <;>
    ring

def evalVerbitsky (v : Fin 10 → R) (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 0 => v 3 * x 3 + v 3 * x 12 + v 4 * x 5 - v 4 * x 10 + v 5 * x 6 + v 5 * x 9 - 2 * (v 6 * x 0)
  | 1 => v 3 * x 13 - v 4 * x 11 + v 5 * x 7 - v 6 * x 1 + v 7 * x 8 + v 8 * x 2 + v 9 * x 4
  | 2 => v 3 * x 14 - v 4 * x 7 - v 5 * x 11 - v 6 * x 2 + v 7 * x 4 - v 8 * x 1 - v 9 * x 8
  | 3 => v 0 * x 0 + v 3 * x 15 + v 7 * x 5 - v 7 * x 10 - v 9 * x 6 - v 9 * x 9
  | 4 => v 3 * x 7 + v 4 * x 14 - v 5 * x 13 - v 6 * x 4 - v 7 * x 2 + v 8 * x 8 - v 9 * x 1
  | 5 => v 1 * x 0 + v 4 * x 15 - v 7 * x 3 - v 7 * x 12 + v 8 * x 6 + v 8 * x 9
  | 6 => v 2 * x 0 + v 5 * x 15 - v 8 * x 5 + v 8 * x 10 + v 9 * x 3 + v 9 * x 12
  | 7 => v 0 * x 4 - v 1 * x 2 + v 2 * x 1 + v 6 * x 7 + v 7 * x 14 + v 8 * x 11 + v 9 * x 13
  | 8 => v 3 * x 11 + v 4 * x 13 + v 5 * x 14 - v 6 * x 8 - v 7 * x 1 - v 8 * x 4 + v 9 * x 2
  | 9 => v 2 * x 0 + v 5 * x 15 - v 8 * x 5 + v 8 * x 10 + v 9 * x 3 + v 9 * x 12
  | 10 => -(v 1 * x 0) - v 4 * x 15 + v 7 * x 3 + v 7 * x 12 - v 8 * x 6 - v 8 * x 9
  | 11 => v 0 * x 8 - v 1 * x 1 - v 2 * x 2 + v 6 * x 11 + v 7 * x 13 - v 8 * x 7 - v 9 * x 14
  | 12 => v 0 * x 0 + v 3 * x 15 + v 7 * x 5 - v 7 * x 10 - v 9 * x 6 - v 9 * x 9
  | 13 => v 0 * x 1 + v 1 * x 8 - v 2 * x 4 + v 6 * x 13 - v 7 * x 11 + v 8 * x 14 - v 9 * x 7
  | 14 => v 0 * x 2 + v 1 * x 4 + v 2 * x 8 + v 6 * x 14 - v 7 * x 7 - v 8 * x 13 + v 9 * x 11
  | _ => v 0 * x 3 + v 0 * x 12 + v 1 * x 5 - v 1 * x 10 + v 2 * x 6 + v 2 * x 9 + 2 * (v 6 * x 15)

lemma finIndex0 : Fin.ofNat 16 0 = (0 : Fin 16) := by decide
lemma finIndex1 : Fin.ofNat 16 1 = (1 : Fin 16) := by decide
lemma finIndex2 : Fin.ofNat 16 2 = (2 : Fin 16) := by decide
lemma finIndex3 : Fin.ofNat 16 3 = (3 : Fin 16) := by decide
lemma finIndex4 : Fin.ofNat 16 4 = (4 : Fin 16) := by decide
lemma finIndex5 : Fin.ofNat 16 5 = (5 : Fin 16) := by decide
lemma finIndex6 : Fin.ofNat 16 6 = (6 : Fin 16) := by decide
lemma finIndex7 : Fin.ofNat 16 7 = (7 : Fin 16) := by decide
lemma finIndex8 : Fin.ofNat 16 8 = (8 : Fin 16) := by decide
lemma finIndex9 : Fin.ofNat 16 9 = (9 : Fin 16) := by decide
lemma finIndex10 : Fin.ofNat 16 10 = (10 : Fin 16) := by decide
lemma finIndex11 : Fin.ofNat 16 11 = (11 : Fin 16) := by decide
lemma finIndex12 : Fin.ofNat 16 12 = (12 : Fin 16) := by decide
lemma finIndex13 : Fin.ofNat 16 13 = (13 : Fin 16) := by decide
lemma finIndex14 : Fin.ofNat 16 14 = (14 : Fin 16) := by decide
lemma finIndex15 : Fin.ofNat 16 15 = (15 : Fin 16) := by decide

set_option maxHeartbeats 1800000 in
lemma evalVerbitsky_eq (v : Fin 10 → R) (x : Fin 16 → R) (s : Fin 16) :
    verbitskyLin v x s = evalVerbitsky v x s := by
  fin_cases s <;> simp only [verbitskyLin, sum10] <;>
    norm_num [verbitskyGen,
      hkLI, hkLJ, hkLK, hkLamI, hkLamJ, hkLamK, hkH, hkKIJ, hkKJK, hkKKI,
      opComm, hkWedge, hkContract, Pi.add_apply, Pi.sub_apply, evalVerbitsky, finLit] <;>
    simp -failIfUnchanged only [← Fin.ofNat_eq_cast,
      finIndex0, finIndex1, finIndex2, finIndex3, finIndex4, finIndex5, finIndex6, finIndex7,
      finIndex8, finIndex9, finIndex10, finIndex11, finIndex12, finIndex13, finIndex14, finIndex15] <;> first | rfl | ring | (ring_nf <;> rfl)

set_option maxHeartbeats 1800000 in
lemma finiteOperators (u v : Fin 10 → R) :
    verbitskyLin (so41Bracket u v) = opComm (verbitskyLin u) (verbitskyLin v) := by
  funext x s
  fin_cases s <;>
    norm_num [opComm, evalVerbitsky_eq, evalVerbitsky, so41Bracket] <;> ring

set_option maxHeartbeats 400000 in
lemma faithful (v : Fin 10 → R) (h : verbitskyLin v = 0) : v = 0 := by
  have probe (c r : Fin 16) : evalVerbitsky v (fun i => if i = c then 1 else 0) r = 0 := by
    rw [← evalVerbitsky_eq]
    exact congrFun (congrFun h _) _
  funext k
  fin_cases k
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 0 3
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 0 5
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 0 6
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 3 0
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 5 0
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 6 0
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 1 1
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 8 1
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 2 1
  · simpa [evalVerbitsky, Fin.ext_iff] using probe 4 1

lemma leftRight {p q : ℕ} (A : Fin p → Fin p → R) (B : Fin q → Fin q → R)
    (x : Fin p × Fin q → R) (i : Fin p) (j : Fin q) :
    kronLeft A (kronRight B x) (i,j) = kronRight B (kronLeft A x) (i,j) := by
  simp only [kronLeft, kronRight, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma tensor {p q : ℕ} (A C : Fin p → Fin p → R) (B D : Fin q → Fin q → R) :
    opComm (kronLeft A) (kronRight B) = 0 ∧
    opComm (kronSum A B) (kronSum C D) = kronSum (matComm A C) (matComm B D) := by
  constructor
  · funext x ⟨i,j⟩
    simp [opComm, leftRight]
  · funext x ⟨i,j⟩
    have hl (E F : Fin p → Fin p → R) :
        kronLeft E (kronLeft F x) (i,j) = kronLeft (matMul E F) x (i,j) := by
      simp only [kronLeft, matMul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hr (E F : Fin q → Fin q → R) :
        kronRight E (kronRight F x) (i,j) = kronRight (matMul E F) x (i,j) := by
      simp only [kronRight, matMul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simp only [opComm, Pi.sub_apply, kronSum, kronLeft, kronRight, mul_add, Finset.sum_add_distrib]
    change (kronLeft A (kronLeft C x) (i,j) + kronLeft A (kronRight D x) (i,j) +
      (kronRight B (kronLeft C x) (i,j) + kronRight B (kronRight D x) (i,j))) -
      (kronLeft C (kronLeft A x) (i,j) + kronLeft C (kronRight B x) (i,j) +
      (kronRight D (kronLeft A x) (i,j) + kronRight D (kronRight B x) (i,j))) = _
    rw [hl, hl, hr, hr, leftRight A D, leftRight C B]
    simp only [kronLeft, kronRight, matComm, sub_mul, Finset.sum_sub_distrib]
    ring

abbrev liftIndex {m : ℕ} (a : Fin m) : Fin (m + 2) :=
  ⟨a.val, by omega⟩

abbrev midIndex (m : ℕ) : Fin (m + 2) := ⟨m, by omega⟩

abbrev lastIndex (m : ℕ) : Fin (m + 2) := ⟨m + 1, by omega⟩

def unitMat {n : ℕ} (a b : Fin n) : Fin n → Fin n → R :=
  fun i j => if i = a ∧ j = b then 1 else 0

lemma raiseMat {m : ℕ} (a : Fin m) :
    (llvL m a : Fin (m + 2) → Fin (m + 2) → R) =
      unitMat (liftIndex a) (lastIndex m) + unitMat (lastIndex m) (liftIndex a) -
      (unitMat (liftIndex a) (midIndex m) - unitMat (midIndex m) (liftIndex a)) := by
  rfl

lemma lowerMat {m : ℕ} (a : Fin m) :
    (llvLam m a : Fin (m + 2) → Fin (m + 2) → R) =
      unitMat (liftIndex a) (lastIndex m) + unitMat (lastIndex m) (liftIndex a) +
      (unitMat (liftIndex a) (midIndex m) - unitMat (midIndex m) (liftIndex a)) := by
  rfl

lemma gradeMat (m : ℕ) :
    (llvH m : Fin (m + 2) → Fin (m + 2) → R) =
      (unitMat (midIndex m) (lastIndex m) + unitMat (lastIndex m) (midIndex m)) +
      (unitMat (midIndex m) (lastIndex m) + unitMat (lastIndex m) (midIndex m)) := by
  funext i j
  simp [llvH, boostMat, unitMat, Pi.add_apply, two_mul]

lemma rotVal {m : ℕ} (a b : Fin m) :
    (llvK m a b : Fin (m + 2) → Fin (m + 2) → R) =
      (unitMat (liftIndex a) (liftIndex b) - unitMat (liftIndex b) (liftIndex a)) +
      (unitMat (liftIndex a) (liftIndex b) - unitMat (liftIndex b) (liftIndex a)) := by
  funext i j
  simp [llvK, rotMat, unitMat, Pi.add_apply, Pi.sub_apply, two_mul]

lemma commMatrix {n : ℕ} (A B : Fin n → Fin n → R) :
    matComm A B = matMul A B - matMul B A := rfl

lemma skewEntry {m : ℕ} (A : Fin (m + 2) → Fin (m + 2) → R)
    (i j : Fin (m + 2)) :
    (matMul (matTranspose A) (lorentzEta m) + matMul (lorentzEta m) A) i j =
    A j i * (if j.val = m + 1 then -1 else 1) +
      (if i.val = m + 1 then -1 else 1) * A i j := by
  let d : Fin (m + 2) → R := fun k => if k.val = m + 1 then -1 else 1
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) R := A
  change ((M.transpose * Matrix.diagonal d) + (Matrix.diagonal d * M)) i j = _
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

lemma mulAdd {n : ℕ} (A B C : Fin n → Fin n → R) :
    matMul A (B + C) = matMul A B + matMul A C := by
  funext i j
  simp [matMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma addMul {n : ℕ} (A B C : Fin n → Fin n → R) :
    matMul (A + B) C = matMul A C + matMul B C := by
  funext i j
  simp [matMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma mulSub {n : ℕ} (A B C : Fin n → Fin n → R) :
    matMul A (B - C) = matMul A B - matMul A C := by
  funext i j
  simp [matMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma subMul {n : ℕ} (A B C : Fin n → Fin n → R) :
    matMul (A - B) C = matMul A C - matMul B C := by
  funext i j
  simp [matMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma unitMul {n : ℕ} (a b c d : Fin n) :
    matMul (unitMat a b : Fin n → Fin n → R) (unitMat c d) =
      if b = c then unitMat a d else 0 := by
  funext i j
  rw [matMul, Finset.sum_eq_single b]
  · by_cases h : b = c <;> by_cases hi : i = a <;> by_cases hj : j = d <;>
      simp [unitMat, h, hi, hj]
  · intro k _ hk
    simp [unitMat, hk]
  · simp

lemma lift_eq {m : ℕ} (a b : Fin m) : liftIndex a = liftIndex b ↔ a = b := by
  simp [Fin.ext_iff]

lemma lift_mid {m : ℕ} (a : Fin m) : liftIndex a ≠ midIndex m := by
  simp [Fin.ext_iff, Nat.ne_of_lt a.isLt]

lemma lift_last {m : ℕ} (a : Fin m) : liftIndex a ≠ lastIndex m := by
  have h : a.val ≠ m + 1 := by omega
  simpa [Fin.ext_iff] using h

lemma mid_last (m : ℕ) : midIndex m ≠ lastIndex m := by
  simp [Fin.ext_iff]

lemma mid_lift {m : ℕ} (a : Fin m) : midIndex m ≠ liftIndex a :=
  (lift_mid a).symm

lemma last_lift {m : ℕ} (a : Fin m) : lastIndex m ≠ liftIndex a :=
  (lift_last a).symm

lemma last_mid (m : ℕ) : lastIndex m ≠ midIndex m := (mid_last m).symm

lemma weightTranspose {n : ℕ} (d : Fin n → R) (a b i j : Fin n) :
    unitMat a b j i * d j = d a * unitMat b a i j := by
  by_cases hj : j = a <;> by_cases hi : i = b <;> simp [unitMat, hj, hi]

lemma weightLeft {n : ℕ} (d : Fin n → R) (a b i j : Fin n) :
    d i * unitMat a b i j = d a * unitMat a b i j := by
  by_cases hi : i = a <;> simp [unitMat, hi]

abbrev etaWeight (m : ℕ) (i : Fin (m + 2)) : R :=
  if i.val = m + 1 then -1 else 1

lemma liftWeight {m : ℕ} (a : Fin m) : etaWeight (R := R) m (liftIndex a) = 1 := by
  have h : a.val ≠ m + 1 := by omega
  simp [etaWeight, h]

lemma midWeight (m : ℕ) : etaWeight (R := R) m (midIndex m) = 1 := by
  simp [etaWeight]

lemma lastWeight (m : ℕ) : etaWeight (R := R) m (lastIndex m) = -1 := by
  simp [etaWeight]

lemma etaTranspose {m : ℕ} (a b i j : Fin (m + 2)) :
    unitMat a b j i * etaWeight (R := R) m j =
      etaWeight m a * unitMat b a i j :=
  weightTranspose (etaWeight m) a b i j

lemma etaLeft {m : ℕ} (a b i j : Fin (m + 2)) :
    etaWeight (R := R) m i * unitMat a b i j =
      etaWeight m a * unitMat a b i j :=
  weightLeft (etaWeight m) a b i j

lemma lorentzL {m : ℕ} (a : Fin m) :
    matMul (matTranspose (llvL (R := R) m a)) (lorentzEta m) +
      matMul (lorentzEta m) (llvL m a) = 0 ∧
    matMul (matTranspose (llvLam (R := R) m a)) (lorentzEta m) +
      matMul (lorentzEta m) (llvLam m a) = 0 ∧
    matComm (llvH (R := R) m) (llvL m a) = (fun i j => 2 * llvL m a i j) ∧
    matComm (llvH (R := R) m) (llvLam m a) = (fun i j => -(2 * llvLam m a i j)) ∧
    matComm (llvL (R := R) m a) (llvLam m a) = llvH m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    rw [skewEntry (llvL m a) i j, raiseMat]
    change _ * etaWeight m j + etaWeight m i * _ = 0
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, mul_add, mul_sub]
    simp only [etaTranspose (liftIndex a) (lastIndex m) i j, etaTranspose (lastIndex m) (liftIndex a) i j, etaTranspose (liftIndex a) (midIndex m) i j, etaTranspose (midIndex m) (liftIndex a) i j, etaLeft (liftIndex a) (lastIndex m) i j, etaLeft (lastIndex m) (liftIndex a) i j, etaLeft (liftIndex a) (midIndex m) i j, etaLeft (midIndex m) (liftIndex a) i j,
      liftWeight, midWeight, lastWeight]
    ring
  · funext i j
    rw [skewEntry (llvLam m a) i j, lowerMat]
    change _ * etaWeight m j + etaWeight m i * _ = 0
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, mul_add, mul_sub]
    simp only [etaTranspose (liftIndex a) (lastIndex m) i j, etaTranspose (lastIndex m) (liftIndex a) i j, etaTranspose (liftIndex a) (midIndex m) i j, etaTranspose (midIndex m) (liftIndex a) i j, etaLeft (liftIndex a) (lastIndex m) i j, etaLeft (lastIndex m) (liftIndex a) i j, etaLeft (liftIndex a) (midIndex m) i j, etaLeft (midIndex m) (liftIndex a) i j,
      liftWeight, midWeight, lastWeight]
    ring
  · rw [commMatrix (llvH m) (llvL m a)]
    simp only [gradeMat, raiseMat, mulAdd, addMul, mulSub, subMul,
      unitMul, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid, eq_self, if_true, if_false, zero_add, add_zero,
      sub_zero, zero_sub, mul_zero, zero_mul, two_mul]
    funext i j
    simp -failIfUnchanged only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  · rw [commMatrix (llvH m) (llvLam m a)]
    simp only [gradeMat, lowerMat, mulAdd, addMul, mulSub, subMul,
      unitMul, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid, eq_self, if_true, if_false, zero_add, add_zero,
      sub_zero, zero_sub, mul_zero, zero_mul, two_mul]
    funext i j
    simp -failIfUnchanged only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  · rw [commMatrix (llvL m a) (llvLam m a)]
    simp only [gradeMat, raiseMat, lowerMat, mulAdd, addMul,
      mulSub, subMul, unitMul, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid, eq_self, if_true, if_false,
      zero_add, add_zero, sub_zero, zero_sub, mul_zero, zero_mul]
    all_goals abel

lemma lorentzH (m : ℕ) :
    matMul (matTranspose (llvH (R := R) m)) (lorentzEta m) +
      matMul (lorentzEta m) (llvH m) = 0 := by
  funext i j
  rw [skewEntry (llvH m) i j, gradeMat]
  change _ * etaWeight m j + etaWeight m i * _ = 0
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, mul_add, mul_sub]
  simp only [etaTranspose (midIndex m) (lastIndex m) i j, etaTranspose (lastIndex m) (midIndex m) i j, etaLeft (midIndex m) (lastIndex m) i j, etaLeft (lastIndex m) (midIndex m) i j,
    liftWeight, midWeight, lastWeight]
  ring

set_option maxHeartbeats 400000 in
lemma lorentzK {m : ℕ} (a b : Fin m) :
    matMul (matTranspose (llvK (R := R) m a b)) (lorentzEta m) +
      matMul (lorentzEta m) (llvK m a b) = 0 ∧
    matComm (llvL (R := R) m a) (llvL m b) = 0 ∧
    matComm (llvLam (R := R) m a) (llvLam m b) = 0 ∧
    matComm (llvH (R := R) m) (llvK m a b) = 0 ∧
    (a ≠ b → matComm (llvL (R := R) m a) (llvLam m b) = llvK m a b) ∧
    (∀ c : Fin m,
      matComm (llvK (R := R) m a b) (llvL m c) =
        (fun i j => (if b = c then 2 * llvL m a i j else 0) -
          (if a = c then 2 * llvL m b i j else 0)) ∧
      matComm (llvK (R := R) m a b) (llvLam m c) =
        (fun i j => (if b = c then 2 * llvLam m a i j else 0) -
          (if a = c then 2 * llvLam m b i j else 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    rw [skewEntry (llvK m a b) i j, rotVal]
    change _ * etaWeight m j + etaWeight m i * _ = 0
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, mul_add, mul_sub]
    simp only [etaTranspose (liftIndex a) (liftIndex b) i j, etaTranspose (liftIndex b) (liftIndex a) i j, etaLeft (liftIndex a) (liftIndex b) i j, etaLeft (liftIndex b) (liftIndex a) i j,
      liftWeight, midWeight, lastWeight]
    ring
  · rw [commMatrix (llvL m a) (llvL m b)]
    by_cases h : a = b
    · subst b
      exact sub_self _
    · simp only [raiseMat, mulAdd, addMul, mulSub, subMul, unitMul,
        lift_eq, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid, h, Ne.symm h,
        eq_self, if_true, if_false, zero_add, add_zero, sub_zero, zero_sub] <;> abel
  · rw [commMatrix (llvLam m a) (llvLam m b)]
    by_cases h : a = b
    · subst b
      exact sub_self _
    · simp only [lowerMat, mulAdd, addMul, mulSub, subMul, unitMul,
        lift_eq, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid, h, Ne.symm h,
        eq_self, if_true, if_false, zero_add, add_zero, sub_zero, zero_sub] <;> abel
  · rw [commMatrix (llvH m) (llvK m a b)]
    simp only [gradeMat, rotVal, mulAdd, addMul, mulSub, subMul, unitMul,
      lift_eq, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid,
      eq_self, if_true, if_false, zero_add, add_zero, sub_zero, sub_self]
  · intro h
    rw [commMatrix (llvL m a) (llvLam m b)]
    simp only [raiseMat, lowerMat, rotVal, mulAdd, addMul, mulSub, subMul, unitMul,
      lift_eq, lift_mid, lift_last, mid_last, mid_lift, last_lift, last_mid, h, Ne.symm h,
      eq_self, if_true, if_false, zero_add, add_zero, sub_zero, zero_sub] <;> abel
  · intro c
    constructor
    · rw [commMatrix (llvK m a b) (llvL m c)]
      by_cases ha : a = c <;> by_cases hb : b = c <;>
        simp only [raiseMat, rotVal, mulAdd, addMul,
          mulSub, subMul, unitMul, lift_eq, lift_mid, lift_last, mid_last,
          mid_lift, last_lift, last_mid, eq_comm, ha, hb, if_true, if_false, zero_add, add_zero,
          sub_zero, zero_sub, two_mul] <;>
        funext i j <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] <;> ring
    · rw [commMatrix (llvK m a b) (llvLam m c)]
      by_cases ha : a = c <;> by_cases hb : b = c <;>
        simp only [lowerMat, rotVal, mulAdd, addMul,
          mulSub, subMul, unitMul, lift_eq, lift_mid, lift_last, mid_last,
          mid_lift, last_lift, last_mid, eq_comm, ha, hb, if_true, if_false, zero_add, add_zero,
          sub_zero, zero_sub, two_mul] <;>
        funext i j <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] <;> ring

end OMA.P_mo_331858

open OMA.P_mo_331858

theorem OMA.solution : type_of% @OMA.S_mo_331858.main := by
  refine ⟨fun R _ => kahler, ?_, ?_⟩
  · intro R _
    exact ⟨wedge, fun v => (finiteMatrix v v).1,
      fun u v => ⟨(finiteMatrix u v).2, finiteOperators u v⟩, faithful⟩
  · intro R _
    exact ⟨fun p q => tensor, fun m => ⟨lorentzL, lorentzH m, lorentzK⟩⟩
