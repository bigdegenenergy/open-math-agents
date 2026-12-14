import OMAStatements.S_mo_127478
import Mathlib

open OMA.S_mo_127478
open scoped BigOperators Matrix

namespace OMA.P_mo_127478

lemma sum_eq {M : Type*} [AddCommMonoid M] :
    ∀ (m : ℕ) (f : Fin m → M), finSum m f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by rw [finSum, sum_eq, Fin.sum_univ_castSucc]; rfl

lemma spike (m k : ℕ) (a : ℤ) :
    (∑ j : Fin m, if j.val = k then a else 0) = if k < m then a else 0 := by
  split_ifs with h
  · let t : Fin m := ⟨k, h⟩
    rw [Finset.sum_eq_single t]
    · simp [t]
    · intro j _ hj
      have hj' : j.val ≠ k := fun e => hj (Fin.ext e)
      simp [hj']
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ k := by have := j.isLt; omega
    simp [hj]

lemma rowA (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 1)) :
    finSum (n - 1) (fun j => cartanA (n - 1) i j * dimVecA n j) = frameVecA n i := by
  have hi := i.isLt
  have e : ∀ j : Fin (n - 1), cartanA (n - 1) i j * dimVecA n j =
      (if j.val = i.val then 2 * ((i.val : ℤ) + 1) else 0) +
      (if j.val = i.val + 1 then -((i.val : ℤ) + 2) else 0) +
      (if j.val = i.val - 1 then -(i.val : ℤ) else 0) := by
    intro j
    unfold cartanA dimVecA
    split_ifs <;> (try omega) <;> push_cast <;> omega
  simp only [sum_eq, e, Finset.sum_add_distrib, spike, hi, if_true, frameVecA]
  have hp : i.val - 1 < n - 1 := by omega
  rw [if_pos hp]
  split_ifs <;> omega

lemma dimA (n : ℕ) (hn : 2 ≤ n) :
    nakajimaDim (cartanA (n - 1)) (dimVecA n) (frameVecA n) = (n : ℤ) * ((n : ℤ) - 1) := by
  unfold nakajimaDim
  simp_rw [rowA n hn, two_mul, add_sub_cancel_right, sum_eq]
  have e : ∀ j : Fin (n - 1), dimVecA n j * frameVecA n j =
      if j.val = n - 2 then (n : ℤ) * ((n : ℤ) - 1) else 0 := by
    intro j
    unfold dimVecA frameVecA
    split_ifs <;> (try omega)
    have he : (j.val : ℤ) + 1 = (n : ℤ) - 1 := by omega
    rw [he, mul_comm]
  simp only [e, spike, if_pos (show n - 2 < n - 1 by omega)]

lemma mm {K : Type*} [CommRing K] {m p q : ℕ}
    (A : Fin m → Fin p → K) (B : Fin p → Fin q → K) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  funext i k
  simp [matMul, Matrix.mul_apply, sum_eq]

lemma mv {K : Type*} [CommRing K] {m p : ℕ}
    (A : Fin m → Fin p → K) (x : Fin p → K) :
    matVec A x = Matrix.of A *ᵥ x := by
  funext i
  simp [matVec, Matrix.mulVec, dotProduct, sum_eq]

lemma idM {K : Type*} [CommRing K] (m : ℕ) :
    Matrix.of (matOne (K := K) m) = (1 : Matrix (Fin m) (Fin m) K) := by
  funext i j
  simp [matOne, Matrix.one_apply, Fin.ext_iff]

lemma dlinear (v w : Fin 4 → ℤ)
    (h : ∀ i, finSum 4 (fun j => cartanD4 i j * v j) = w i) :
    v 0 = 2 * w 0 + w 1 + w 2 + w 3 ∧
    2 * v 1 = v 0 + w 1 ∧ 2 * v 2 = v 0 + w 2 ∧ 2 * v 3 = v 0 + w 3 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [finSum, cartanD4] at h0 h1 h2 h3
  change 2 * v 0 + -v 1 + -v 2 + -v 3 = w 0 at h0
  change -v 0 + 2 * v 2 = w 2 at h2
  change -v 0 + 2 * v 3 = w 3 at h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ddim (v w : Fin 4 → ℤ)
    (h : ∀ i, finSum 4 (fun j => cartanD4 i j * v j) = w i) :
    2 * nakajimaDim cartanD4 v w = (v 0)^2 + (w 1)^2 + (w 2)^2 + (w 3)^2 := by
  obtain ⟨h0,h1,h2,h3⟩ := dlinear v w h
  unfold nakajimaDim
  simp_rw [h, two_mul, add_sub_cancel_right]
  rw [← two_mul]
  change 2 * (0 + v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3) = _
  calc
    _ = v 0 * (2 * w 0) + (2 * v 1) * w 1 + (2 * v 2) * w 2 + (2 * v 3) * w 3 := by ring
    _ = _ := by
      rw [h1, h2, h3]
      linear_combination -v 0 * h0

lemma uniqueCalc : ∀ a b c d : Fin 7,
    (a.val + b.val) % 2 = 0 → (a.val + c.val) % 2 = 0 → (a.val + d.val) % 2 = 0 →
    b.val + c.val + d.val ≤ a.val →
    a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2 = 48 →
    a.val = 6 ∧ b.val = 2 ∧ c.val = 2 ∧ d.val = 2 := by decide +kernel

lemma small (a b c d : ℕ)
    (h : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 = 48) :
    a < 7 ∧ b < 7 ∧ c < 7 ∧ d < 7 := by
  have bound (x : ℕ) (hx : (x : ℤ)^2 ≤ 48) : x < 7 := by
    by_contra! hn
    have hg : (7 : ℤ) ≤ x := by exact_mod_cast hn
    nlinarith [sq_nonneg ((x : ℤ) - 7)]
  exact ⟨bound a (by nlinarith [sq_nonneg (b : ℤ), sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)]),
    bound b (by nlinarith [sq_nonneg (a : ℤ), sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)]),
    bound c (by nlinarith [sq_nonneg (a : ℤ), sq_nonneg (b : ℤ), sq_nonneg (d : ℤ)]),
    bound d (by nlinarith [sq_nonneg (a : ℤ), sq_nonneg (b : ℤ), sq_nonneg (c : ℤ)])⟩

def d4Slice (i1 i2 : Fin 8) : ℕ :=
  finSum 8 fun j1 => finSum 8 fun j2 =>
  finSum 8 fun k1 => finSum 8 fun k2 =>
    if (vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ +
        spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩ +
        spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩ = 0) ∧
       (vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ +
        spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩ +
        spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩ = 0) ∧
       (vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ +
        spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩ +
        spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩ = 0) ∧
       (vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ +
        spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩ +
        spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩ = 0)
    then 1 else 0

set_option maxHeartbeats 0 in
lemma sliceCount (i j : Fin 8) :
    d4Slice i j = if i = j then 28 else if i.val / 2 = j.val / 2 then 160 else 72 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma tensorCount : tensorZeroWeightMultD4 = 4960 := by
  change (finSum 8 fun i => finSum 8 (d4Slice i)) = 4960
  have hs : d4Slice = fun i j =>
      if i = j then 28 else if i.val / 2 = j.val / 2 then 160 else 72 :=
    funext fun i => funext fun j => sliceCount i j
  rw [hs]
  decide +kernel

end OMA.P_mo_127478

open OMA.P_mo_127478

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_127478.main := by
  refine ⟨fun n hn => ⟨rowA n hn, dimA n hn⟩, ?_, ?_, by decide, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro K _ B S j i h
    obtain ⟨hS, hi⟩ := h
    change Matrix.of (matMul S B) = 0 at hS
    change Matrix.of (matMul i j) = Matrix.of (matMul B S) at hi
    simp only [mm] at hS hi
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u
      change matVec (matMul j i) (matVec (matMul j B) u) = 0
      simp only [mv, mm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.of i) (Matrix.of j), hi, Matrix.mul_assoc, hS]
      simp
    · intro v
      simp only [springerEndo, mv, mm, Matrix.mulVec_mulVec, Matrix.mul_assoc, hi]
    · intro w
      simp only [springerEndo, mv, mm, Matrix.mulVec_mulVec]
    · change Matrix.of (matMul (matMul j i) (matMul (matMul j i) (matMul j i))) = 0
      simp only [mm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.of i) (Matrix.of j), hi, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.of i) (Matrix.of j), hi, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.of S) (Matrix.of B), hS]
      simp
    · intro g gI G GI hg hG
      have hg' : Matrix.of (matMul gI g) = Matrix.of (matOne 1) := congrArg Matrix.of hg.2
      have hG' : Matrix.of (matMul GI G) = Matrix.of (matOne 2) := congrArg Matrix.of hG.2
      simp only [mm, idM] at hg' hG'
      dsimp only [isNakajimaA2Rep, springerEndo]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change Matrix.of (matMul (matMul (matMul g S) GI) (matMul (matMul G B) gI)) = 0
        simp only [mm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.of GI) (Matrix.of G), hG', Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.of S) (Matrix.of B), hS]
        simp
      · change Matrix.of (matMul (matMul G i) (matMul j GI)) =
          Matrix.of (matMul (matMul (matMul G B) gI) (matMul (matMul g S) GI))
        simp only [mm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.of gI) (Matrix.of g), hg', Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.of B) (Matrix.of S),
          ← Matrix.mul_assoc (Matrix.of i) (Matrix.of j), hi]
      · change Matrix.of (matMul (matMul j GI) (matMul G i)) = Matrix.of (matMul j i)
        simp only [mm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.of GI) (Matrix.of G), hG', Matrix.one_mul]
  · intro K _ x y z
    refine ⟨fun r _ => if r.val = 0 then 1 else 0, fun _ c => if c.val = 1 then x else 0,
      fun r c => if r.val = c.val then 1 else 0, fun r c => strictUpper3 x y z ⟨r.val, by omega⟩ c,
      ⟨?_, ?_⟩, ?_⟩
    all_goals
      funext r c
      fin_cases r <;> fin_cases c <;>
        norm_num [matMul, springerEndo, finSum, strictUpper3]
  · intro i k
    fin_cases i <;> fin_cases k <;> decide
  · intro a k v h hd
    have e := (dlinear _ _ h).1
    have s := ddim _ _ h
    rw [hd] at s
    fin_cases a <;> norm_num [singleFrameD4] at e s <;> rw [e] at s <;>
      have hk : k ≤ 6 := by
        by_contra! hn
        have hg : (7 : ℤ) ≤ k := by exact_mod_cast hn
        nlinarith [sq_nonneg ((k : ℤ) - 7)]
    all_goals interval_cases k <;> norm_num at s
  · intro v w h hd
    obtain ⟨e0,e1,e2,e3⟩ := dlinear _ _ h
    have s := ddim _ _ h
    rw [hd] at s
    have s' : (v 0 : ℤ)^2 + (w 1 : ℤ)^2 + (w 2 : ℤ)^2 + (w 3 : ℤ)^2 = 48 := s.symm
    obtain ⟨ha,hb,hc,hd'⟩ := small _ _ _ _ s'
    obtain ⟨r0,r1,r2,r3⟩ := uniqueCalc ⟨v 0,ha⟩ ⟨w 1,hb⟩ ⟨w 2,hc⟩ ⟨w 3,hd'⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by change v 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 48; exact_mod_cast s')
    change v 0 = 6 ∧ v 1 = 4 ∧ v 2 = 4 ∧ v 3 = 4 ∧ w 0 = 0 ∧ w 1 = 2 ∧ w 2 = 2 ∧ w 3 = 2
    change v 0 = 6 at r0
    change w 1 = 2 at r1
    change w 2 = 2 at r2
    change w 3 = 2 at r3
    exact ⟨r0, by omega, by omega, by omega, by omega, r1, r2, r3⟩
  · exact ⟨tensorCount, by rw [tensorCount]; decide⟩
