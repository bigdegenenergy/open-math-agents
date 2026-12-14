import OMAStatements.S_mo_47690
import Mathlib

open OMA.S_mo_47690
open scoped Matrix BigOperators

namespace OMA.P_mo_47690

@[simp] theorem sum_eq {n : Nat} (f : Fin n → Int) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

@[simp] theorem dot_eq {n : Nat} (u v : Fin n → Int) : dot u v = u ⬝ᵥ v := by
  simp [dot, dotProduct]

@[simp] theorem mat_eq {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) :
    matVec M v = (M : Matrix (Fin n) (Fin n) Int) *ᵥ v := by
  funext i
  simp [matVec, Matrix.mulVec, dotProduct]

theorem symm {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix Q j i = cartanMatrix Q i j := by
  simp [cartanMatrix, eq_comm (a := j) (b := i), Q.adj_symm j i]

theorem cartan_apply {n : Nat} (Q : LoopFreeQuiver n) (v : Fin n → Int) (i : Fin n) :
    matVec (cartanMatrix Q) v i = 2 * v i - matVec (adjInt Q) v i := by
  simp only [matVec, sum_eq]
  calc
    (∑ j, cartanMatrix Q i j * v j) =
        ∑ j, (Matrix.diagonal (fun _ : Fin n => (2 : Int)) i j * v j -
          adjInt Q i j * v j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [cartanMatrix, adjInt, Q.adj_diag]
      · simp [cartanMatrix, Matrix.diagonal_apply_ne _ h, adjInt, h]
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      congr 1
      change (Matrix.diagonal (fun _ : Fin n => (2 : Int)) i ⬝ᵥ v) = 2 * v i
      simp

set_option maxHeartbeats 1000000 in
theorem reflection {n : Nat} (Q : LoopFreeQuiver n) (v w : Fin n → Int) (k : Fin n) :
    (∀ i, nakajimaWeight Q (reflectDimVec Q k v w) w i =
      weylReflect Q k (nakajimaWeight Q v w) i) ∧
    nakajimaDim Q (reflectDimVec Q k v w) w = nakajimaDim Q v w := by
  let a := nakajimaWeight Q v w k
  let C : Matrix (Fin n) (Fin n) Int := cartanMatrix Q
  let c : Fin n → Int := fun i => C i k
  have hv : reflectDimVec Q k v w = v + Pi.single k a := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [reflectDimVec, a, nakajimaWeight, cartan_apply]
      ring
    · simp [reflectDimVec, hi, Pi.single_eq_of_ne hi]
  have hs : C *ᵥ Pi.single k a = a • c := by
    funext i
    change (C i ⬝ᵥ Pi.single k a) = a * C i k
    rw [dotProduct_single, mul_comm]
  have hc : v ⬝ᵥ c = (C *ᵥ v) k := by
    rw [dotProduct_comm]
    congr 1
    exact funext (symm Q k)
  have hd : c k = 2 := by simp [c, C, cartanMatrix]
  have ha : a = w k - (C *ᵥ v) k := by simp [a, C, nakajimaWeight]
  refine ⟨fun i => ?_, ?_⟩
  · simp only [nakajimaWeight, weylReflect, hv, mat_eq]
    change w i - (C *ᵥ (v + Pi.single k a)) i =
      w i - (C *ᵥ v) i - (w k - (C *ᵥ v) k) * C i k
    rw [← ha, Matrix.mulVec_add, hs]
    change w i - ((C *ᵥ v) i + a * C i k) = _
    ring
  · simp only [nakajimaDim, quadForm, dot_eq, mat_eq, hv]
    change 2 * ((v + Pi.single k a) ⬝ᵥ w) -
      ((v + Pi.single k a) ⬝ᵥ C *ᵥ (v + Pi.single k a)) =
      2 * (v ⬝ᵥ w) - (v ⬝ᵥ C *ᵥ v)
    simp only [Matrix.mulVec_add, hs, add_dotProduct, dotProduct_add, single_dotProduct,
      dotProduct_smul, smul_eq_mul, hc, Pi.smul_apply, hd]
    rw [ha]
    ring

@[simp] theorem join_left {n : Nat} (v w : Fin n → Int) (i : Fin n) :
    joinVec v w (i.castAdd n) = v i := by simp [joinVec, i.isLt]

@[simp] theorem join_right {n : Nat} (v w : Fin n → Int) (i : Fin n) :
    joinVec v w (i.natAdd n) = w i := by simp [joinVec, show ¬ n + i.val < n by omega]

@[simp] theorem swap_left {n : Nat} (i : Fin n) :
    swapIdx (i.castAdd n) = i.natAdd n := by
  simp [swapIdx, i.isLt, Fin.ext_iff, Nat.add_comm]

@[simp] theorem swap_right {n : Nat} (i : Fin n) :
    swapIdx (i.natAdd n) = i.castAdd n := by
  simp [swapIdx, show ¬ n + i.val < n by omega, Fin.ext_iff]

@[simp] theorem block_left {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (i.castAdd n) (j.castAdd n) = cartanMatrix Q i j := by
  simp [cartanMatrix, doubledCopyQuiver, i.isLt, j.isLt, Fin.ext_iff]

@[simp] theorem block_right {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (i.natAdd n) (j.natAdd n) = cartanMatrix Q i j := by
  simp [cartanMatrix, doubledCopyQuiver, Fin.ext_iff,
    show ¬ n + i.val < n by omega, show ¬ n + j.val < n by omega]

@[simp] theorem block_cross {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (i.castAdd n) (j.natAdd n) =
      Matrix.diagonal (fun _ : Fin n => (-1 : Int)) i j := by
  have h : i.val ≠ j.val + n := by have := i.isLt; omega
  simp [cartanMatrix, doubledCopyQuiver, Matrix.diagonal_apply, Fin.ext_iff, i.isLt,
    h, show ¬ n + j.val < n by omega]
  split <;> norm_num

@[simp] theorem block_cross' {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (i.natAdd n) (j.castAdd n) =
      Matrix.diagonal (fun _ : Fin n => (-1 : Int)) i j := by
  rw [symm (doubledCopyQuiver Q) (j.castAdd n) (i.natAdd n), block_cross]
  simp [Matrix.diagonal_apply, eq_comm (a := j) (b := i)]

theorem block_mul {n : Nat} (Q : LoopFreeQuiver n) (v w : Fin n → Int) (i : Fin n) :
    matVec (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) (i.castAdd n) =
      matVec (cartanMatrix Q) v i - w i ∧
    matVec (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) (i.natAdd n) =
      matVec (cartanMatrix Q) w i - v i := by
  constructor <;> unfold matVec <;>
    simp only [sum_eq, Fin.sum_univ_add, block_left, block_right, block_cross, block_cross',
      join_left, join_right] <;>
    rw [show ∀ x : Fin n → Int,
      (∑ j, Matrix.diagonal (fun _ : Fin n => (-1 : Int)) i j * x j) = - x i by
        intro x
        change (Matrix.diagonal (fun _ : Fin n => (-1 : Int)) i ⬝ᵥ x) = _
        simp] <;> ring

end OMA.P_mo_47690

open OMA.P_mo_47690

theorem OMA.solution : type_of% @OMA.S_mo_47690.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n Q v w
    have h : quadForm (cartanMatrix Q) v = 2 * dot v v - quadForm (adjInt Q) v := by
      unfold quadForm dot
      simp only [cartan_apply, sum_eq, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨?_, ?_, reflection Q v w⟩
    · unfold repSpaceDim gaugeGroupDim nakajimaDim
      rw [h]
      ring
    · simp only [nakajimaDim, quadForm, dot, nakajimaWeight, sum_eq]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
  · intro n Q
    refine ⟨symm Q, fun u v => ?_⟩
    simp only [dot_eq, mat_eq]
    rw [dotProduct_comm _ v]
    exact (Matrix.dotProduct_transpose_mulVec (cartanMatrix Q) u v).symm
  · intro n Q
    constructor
    · intro i j
      have h (k : Fin n) : k.addNat n = k.natAdd n := by
        simp [Fin.ext_iff, Nat.add_comm]
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [h, swap_left, swap_right, block_left, block_right, block_cross, block_cross']
    · intro v w
      unfold nakajimaDim quadForm dot
      simp only [sum_eq, Fin.sum_univ_add, join_left, join_right, (block_mul Q v w _).1,
        (block_mul Q v w _).2, mul_sub, Finset.sum_sub_distrib]
      rw [show (∑ i, w i * v i) = ∑ i, v i * w i from dotProduct_comm w v]
      ring
  · refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
    intro x hx
    obtain ⟨i, hi⟩ := hx
    change Fin 2 → Int at x
    let M : Fin 2 → Fin 2 → Int := cartanMatrix (doubledCopyQuiver quiverA1)
    have h00 : M 0 0 = 2 := by decide +kernel
    have h01 : M 0 1 = -1 := by decide +kernel
    have h10 : M 1 0 = -1 := by decide +kernel
    have h11 : M 1 1 = 2 := by decide +kernel
    change 0 < quadForm M x
    simp only [quadForm, dot, matVec, sum_eq, Fin.sum_univ_two, h00, h01, h10, h11]
    have h : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      fin_cases i
      · change x 0 ≠ 0 at hi
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
      · change x 1 ≠ 0 at hi
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
    nlinarith [sq_nonneg (x 0 - x 1)]
