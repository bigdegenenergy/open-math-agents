import OMAStatements.S_mo_464184
import Mathlib

open OMA.S_mo_464184

namespace OMA.P_mo_464184

lemma sum_affine {n : Nat} (a b : Fin n → Int) (c : Int) :
    sumFin (fun i => a i + c * b i) = sumFin a + c * sumFin b := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    ring

lemma sum_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp [sumFin, ih, Nat.cast_succ]; ring

def weight (b : Bool) : Int := if b then 1 else 0

lemma sum_weight {n : Nat} (hit : Fin n → Bool) :
    sumFin (fun i => weight (hit i)) = (countHit hit : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, countHit, ih, Nat.cast_add]
    cases hit (Fin.last n) <;> rfl

lemma count_true (n : Nat) : countHit (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countHit, ih]

lemma pairs_affine {n : Nat} (a b d : Fin n → Fin n → Int) (c : Int)
    (h : ∀ i j, i ≠ j → a i j = b i j + c * d i j) :
    sumStrictPairs a = sumStrictPairs b + c * sumStrictPairs d := by
  induction n with
  | zero => simp [sumStrictPairs]
  | succ n ih =>
    have hrow : (fun i : Fin n => a i.castSucc (Fin.last n)) =
        fun i => b i.castSucc (Fin.last n) + c * d i.castSucc (Fin.last n) :=
      funext fun i => h _ _ (Fin.castSucc_ne_last i)
    simp only [sumStrictPairs, hrow, sum_affine]
    rw [ih _ _ _ (fun i j hij => h _ _ (fun e => hij (Fin.castSucc_inj.mp e)))]
    ring

lemma pairs_weight {n : Nat} (hit : Fin n → Bool) :
    2 * sumStrictPairs (fun i j => weight (hit i) * weight (hit j)) =
      (countHit hit : Int) * ((countHit hit : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : (fun i : Fin n => weight (hit i.castSucc) * weight (hit (Fin.last n))) =
        fun i => 0 + weight (hit (Fin.last n)) * weight (hit i.castSucc) :=
      funext fun i => by ring
    have hz : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by simp [sum_const]
    have hw : sumFin (fun i : Fin n => weight (hit i.castSucc)) =
        (countHit (fun i : Fin n => hit i.castSucc) : Int) :=
      sum_weight (fun i : Fin n => hit i.castSucc)
    rw [sumStrictPairs, hr, sum_affine, hz, zero_add, hw, countHit, Nat.cast_add, mul_add, ih]
    cases hit (Fin.last n) <;> simp [weight] <;> ring

lemma cusp (P : SncLogSurface) (h : isEllipticCuspCompactification P) :
    logC2 P = P.c2 ∧ logC1Sq P = P.kSq - sumFin P.selfInt ∧
    (logBMYDeficit P = 0 ↔ 3 * P.c2 = P.kSq - sumFin P.selfInt) := by
  have hp : sumStrictPairs P.pairInt = 0 := by
    convert pairs_affine P.pairInt (fun _ _ => 0) P.pairInt 0 (by simp [h.2]) using 1
    simp [show ∀ n, sumStrictPairs (fun _ _ : Fin n => (0 : Int)) = 0 from by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [sumStrictPairs, sum_const, ih]]
  have he : compEuler2gMinus2 P = fun _ => 0 := funext h.1
  have hk : P.kDot = fun i => 0 + (-1) * P.selfInt i :=
    funext fun i => by have := h.1 i; unfold compEuler2gMinus2 at this; omega
  have hs : kDotD P = -sumFin P.selfInt := by
    unfold kDotD
    rw [hk, sum_affine, sum_const]
    ring
  have hc2 : logC2 P = P.c2 := by simp [logC2, he, sum_const, hp]
  have hc1 : logC1Sq P = P.kSq - sumFin P.selfInt := by
    simp [logC1Sq, dSq, hs, hp]; ring
  exact ⟨hc2, hc1, by rw [logBMYDeficit, hc2, hc1, sub_eq_zero]⟩

end OMA.P_mo_464184

open OMA.P_mo_464184

theorem OMA.solution : type_of% @OMA.S_mo_464184.main := by
  refine ⟨cusp, ?_, ?_, ?_, by decide⟩
  · intro P hit hpair
    let Q := blowUpLog P hit hpair
    change logC1Sq Q = _ ∧ 2 * logC2 Q = _ ∧ _
    let w := fun i => weight (hit i)
    have hk : sumFin Q.kDot = sumFin P.kDot + (countHit hit : Int) - 1 := by
      change sumFin (Fin.lastCases (-1) (fun i => if hit i then P.kDot i + 1 else P.kDot i)) = _
      simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
      have e : (fun i => if hit i then P.kDot i + 1 else P.kDot i) = fun i => P.kDot i + 1 * w i :=
        funext fun i => by cases hi : hit i <;> simp [w, weight, hi]
      rw [e, sum_affine, sum_weight]
      ring
    have hs : sumFin Q.selfInt = sumFin P.selfInt - (countHit hit : Int) - 1 := by
      change sumFin (Fin.lastCases (-1) (fun i => if hit i then P.selfInt i - 1 else P.selfInt i)) = _
      simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
      have e : (fun i => if hit i then P.selfInt i - 1 else P.selfInt i) = fun i => P.selfInt i + (-1) * w i :=
        funext fun i => by cases hi : hit i <;> simp [w, weight, hi, sub_eq_add_neg]
      rw [e, sum_affine, sum_weight]
      ring
    have he : sumFin (compEuler2gMinus2 Q) = sumFin (compEuler2gMinus2 P) - 2 := by
      change sumFin (compEuler2gMinus2 Q) = _
      rw [show compEuler2gMinus2 Q = (fun i => Q.kDot i + 1 * Q.selfInt i) from by
        funext i; simp [compEuler2gMinus2]]
      rw [sum_affine, hk, hs, show compEuler2gMinus2 P = (fun i => P.kDot i + 1 * P.selfInt i) from by
        funext i; simp [compEuler2gMinus2], sum_affine]
      ring
    have hp : 2 * sumStrictPairs Q.pairInt = 2 * sumStrictPairs P.pairInt -
        (countHit hit : Int) * ((countHit hit : Int) - 1) + 2 * (countHit hit : Int) := by
      change 2 * sumStrictPairs (blowUpLogPairInt P hit) = _
      simp only [sumStrictPairs]
      rw [pairs_affine _ P.pairInt (fun i j => w i * w j) (-1) (by
        intro i j hij
        simp only [blowUpLogPairInt, Fin.castSucc_inj, hij, if_false, Fin.lastCases_castSucc]
        cases hi : hit i <;> cases hj : hit j <;> simp [w, weight, hi, hj, sub_eq_add_neg])]
      have er : (fun i => blowUpLogPairInt P hit i.castSucc (Fin.last P.numComp)) = w :=
        funext fun i => by simp [blowUpLogPairInt, Fin.castSucc_ne_last, w, weight]
      rw [er, show sumFin w = (countHit hit : Int) from sum_weight hit, mul_add]
      have hh := pairs_weight hit
      change 2 * sumStrictPairs (fun i j => w i * w j) = _ at hh
      linarith
    have h1 : logC1Sq Q = logC1Sq P - ((countHit hit : Int) - 2) ^ 2 := by
      unfold logC1Sq kDotD dSq
      rw [hk, hs, hp]
      change P.kSq - 1 + _ + _ = _
      ring
    have h2 : 2 * logC2 Q = 2 * logC2 P -
        ((countHit hit : Int) - 1) * ((countHit hit : Int) - 2) := by
      unfold logC2
      rw [he]
      change 2 * (P.c2 + 1 + _ + _) = _
      linarith
    refine ⟨h1, h2, ?_⟩
    intro hb
    change logBMYDeficit P ≤ logBMYDeficit Q ∧ (logBMYDeficit Q = logBMYDeficit P ↔ _)
    have hn : countHit hit = 0 ∨ countHit hit = 1 ∨ countHit hit = 2 := by omega
    rcases hn with hn | hn | hn <;>
      norm_num [hn] at h1 h2 ⊢ <;> unfold logBMYDeficit <;> omega
  · intro d
    have hp : 2 * sumStrictPairs (p2Lines d).pairInt = (d : Int) * ((d : Int) - 1) := by
      change 2 * sumStrictPairs (fun i j : Fin d => if i = j then 0 else 1) = _
      rw [pairs_affine _ (fun i j : Fin d => weight true * weight true) (fun _ _ => 0) 0
        (by intro i j hij; simp [hij, weight]), zero_mul, add_zero]
      simpa only [count_true] using pairs_weight (fun _ : Fin d => true)
    have h1 : logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 := by
      simp only [logC1Sq, kDotD, dSq, p2Lines, sum_const] at hp ⊢
      rw [hp]
      ring
    have h2 : 2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) := by
      change 2 * (3 + sumFin (fun _ : Fin d => (-2 : Int)) + sumStrictPairs (p2Lines d).pairInt) = _
      rw [sum_const]
      linear_combination hp
    have hd : 2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) := by
      unfold logBMYDeficit
      linear_combination 3 * h2 - 2 * h1
    refine ⟨h1, h2, hd, fun h => ⟨?_, ?_⟩⟩
    · have hn : 0 ≤ (d : Int) * ((d : Int) - 3) := mul_nonneg (by omega) (by omega)
      omega
    · constructor
      · intro hz
        rw [hz, mul_zero, eq_comm, mul_eq_zero] at hd
        omega
      · rintro rfl
        norm_num at hd
        omega
  · refine ⟨⟨fun _ => rfl, ?_⟩, by decide, by decide, by decide, ?_⟩
    · intro i j
      change Fin 4 at i j
      fin_cases i <;> fin_cases j <;> decide
    intro m hm
    let P := hirzebruchHolzapfelCover m
    have h : isEllipticCuspCompactification P := ⟨fun _ => rfl, fun _ _ => rfl⟩
    obtain ⟨h2, h1, _⟩ := cusp P h
    change logC2 P = (m : Int) at h2
    change logC1Sq P = -(m : Int) - sumFin (fun _ : Fin (4 * m) => (-1 : Int)) at h1
    simp only [sum_const, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hh : logC1Sq P = 3 * (m : Int) := by linarith
    change isEllipticCuspCompactification P ∧ logC1Sq P = _ ∧ logC2 P = _ ∧
      0 < logC1Sq P ∧ logBMYDeficit P = 0
    exact ⟨h, hh, h2, by omega, by unfold logBMYDeficit; omega⟩
