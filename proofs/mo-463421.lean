import OMAStatements.S_mo_463421
import Mathlib

open OMA.S_mo_463421

namespace OMA.P_mo_463421

private theorem delta_neg (a b : Int) : fzDelta (-a) (-b) = -fzDelta a b := by
  unfold fzDelta
  split_ifs <;> first | omega | ring

private theorem delta_swap (a b : Int) : fzDelta a b = fzDelta b a := by
  simp [fzDelta, and_comm, mul_comm]

private theorem delta_opp (a : Int) : fzDelta a (-a) = 0 := by
  unfold fzDelta
  split_ifs <;> omega

private theorem cross {n : Nat} (k l : Fin n) (B : ExchangeMatrix n) (hkl : B k l = 0)
    (hlk : B l k = 0) (h : k ≠ l) (i : Fin n) :
    mutate l B k i = B k i ∧ mutate l B i k = B i k := by
  by_cases hi : i = l
  · subst i
    simp [mutate, hkl, hlk]
  · simp [mutate, h, hi, hkl, hlk, fzDelta]

private theorem commute {n : Nat} (k l : Fin n) (B : ExchangeMatrix n)
    (h : IsSkewSymm B) (hz : B k l = 0) : mutate k (mutate l B) = mutate l (mutate k B) := by
  by_cases he : k = l
  · subst l
    rfl
  have hz' : B l k = 0 := by rw [h.2 k l, hz, neg_zero]
  funext i j
  change (if i = k ∨ j = k then -mutate l B i j
    else mutate l B i j + fzDelta (mutate l B i k) (mutate l B k j)) =
    (if i = l ∨ j = l then -mutate k B i j
    else mutate k B i j + fzDelta (mutate k B i l) (mutate k B l j))
  rw [(cross k l B hz hz' he i).2, (cross k l B hz hz' he j).1,
      (cross l k B hz' hz (Ne.symm he) i).2, (cross l k B hz' hz (Ne.symm he) j).1]
  by_cases hk : i = k ∨ j = k
  · have hd : fzDelta (B i l) (B l j) = 0 := by
      rcases hk with rfl | rfl <;> simp [fzDelta, hz, hz']
    by_cases hl : i = l ∨ j = l <;>
      simp [hk, hl, mutate, hd]
  · by_cases hl : i = l ∨ j = l
    · have hd : fzDelta (B i k) (B k j) = 0 := by
        rcases hl with rfl | rfl <;> simp [fzDelta, hz, hz']
      simp [hk, hl, mutate, hd]
    · simp [hk, hl, mutate, add_right_comm]

private theorem rot_eq {α : Type} (n : Nat) (l : List α) : rotateN n l = l.rotate' n := by
  induction n generalizing l with
  | zero => simp [rotateN]
  | succ n ih => cases l <;> simp [rotateN, rotate1, ih, List.rotate'_cons_succ]

private theorem rot_deriv (Q : Quiver) (e : Q.E) (c p : List Q.E) :
    cycleDeriv Q e (rotate1 c) p = cycleDeriv Q e c p := by
  letI : DecidableEq Q.E := Q.decE
  cases c with
  | nil => rfl
  | cons a l =>
    let f := fun i => match rotateN i (a :: l) with
      | b :: rest => decide (b = e ∧ rest = p)
      | [] => false
    have hlen : (rotate1 (a :: l)).length = l.length + 1 := by simp [rotate1]
    have hf : f (l.length + 1) = f 0 := by
      change (match rotateN (a :: l).length (a :: l) with
        | b :: rest => decide (b = e ∧ rest = p)
        | [] => false) = f 0
      rw [rot_eq, List.rotate'_length]
      rfl
    unfold cycleDeriv
    rw [hlen]
    change Int.ofNat ((List.range (l.length + 1)).filter (fun i => f (i + 1))).length =
      Int.ofNat ((List.range (l.length + 1)).filter f).length
    congr 1
    conv_lhs => rw [List.range_succ]
    conv_rhs => rw [List.range_succ_eq_map]
    simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_map,
      List.length_map, Function.comp_def, hf]
    cases f 0 <;> simp [Nat.add_comm]

private theorem fold_add {α : Type} (f : α → Int) (l : List α) (z : Int) :
    l.foldl (fun s a => s + f a) z = z + l.foldl (fun s a => s + f a) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (z + f a), ih (f a), add_assoc]

private theorem deriv_cons (Q : Quiver) (e : Q.E) (t : Int × List Q.E) (W : Potential Q)
    (p : List Q.E) : cyclicDeriv Q e (t :: W) p =
      t.1 * cycleDeriv Q e t.2 p + cyclicDeriv Q e W p := by
  simp only [cyclicDeriv, List.foldl_cons, zero_add]
  exact fold_add _ _ _

private theorem ring_add_zero (K : CommRing1) (x : K.Carrier) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

private theorem ring_mul_one (K : CommRing1) (x : K.Carrier) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

private theorem ring_mul_zero (K : CommRing1) (x : K.Carrier) : K.mul x K.zero = K.zero := by
  let z := K.mul x K.zero
  have h : z = K.add z z := by
    change K.mul x K.zero = _
    conv_lhs => rw [← K.zero_add K.zero, K.left_distrib]
  have hh := congrArg (fun a => K.add a (K.neg z)) h
  simpa only [K.add_neg, K.add_assoc, ring_add_zero] using hh.symm

private theorem ring_zero_mul (K : CommRing1) (x : K.Carrier) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, ring_mul_zero]

private theorem ring_distrib (K : CommRing1) (x y z : K.Carrier) :
    K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm _ z, K.left_distrib, K.mul_comm z x, K.mul_comm z y]

private theorem ring_add_left_comm (K : CommRing1) (x y z : K.Carrier) :
    K.add x (K.add y z) = K.add y (K.add x z) := by
  rw [← K.add_assoc, K.add_comm x y, K.add_assoc]

end OMA.P_mo_463421

open OMA.P_mo_463421

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_463421.main := by
  refine ⟨⟨?_, ?_, commute, ?_⟩, ⟨rot_deriv, ?_, ?_, ?_⟩, ?_, by decide⟩
  · intro n k B h
    constructor
    · intro i
      by_cases hi : i = k
      · simp [mutate, hi, h.1]
      · simp [mutate, hi, h.1, h.2 i k, delta_opp]
    · intro i j
      by_cases hij : i = k ∨ j = k
      · have hji : j = k ∨ i = k := hij.symm
        simp [mutate, hij, hji, h.2 i j]
      · have hji : ¬ (j = k ∨ i = k) := by simpa [or_comm] using hij
        simp only [mutate, if_neg hij, if_neg hji, h.2 i j, h.2 k j, h.2 i k,
          delta_neg, neg_add_rev]
        rw [delta_swap (B k j) (B i k)]
        ring
  · intro n k B _
    funext i j
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [mutate, hi, hj, delta_neg]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i
      fin_cases i <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
  · intro Q e U V p
    unfold cyclicDeriv
    rw [List.foldl_append, fold_add (z := U.foldl _ _)]
  · intro Q e k W p
    induction W with
    | nil => simp [cyclicDeriv]
    | cons t W ih => simp only [List.map_cons, deriv_cons, ih]; ring
  · intro Q a b c hab hbc hac
    have hr : List.range 3 = [0, 1, 2] := by decide
    refine ⟨⟨?_, fun p hp => ?_⟩, ⟨?_, fun p hp => ?_⟩, ⟨?_, fun p hp => ?_⟩,
      fun e p hea heb hec => ?_⟩ <;>
      simp_all [cycleDeriv, List.length_cons, hr, rotateN, rotate1, hab, hbc, hac,
        Ne.symm hab, Ne.symm hbc, Ne.symm hac, ne_comm]
  · intro K
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp [algMul, K.mul_assoc, ring_distrib, K.left_distrib, K.add_assoc]
    · intro x
      cases x
      simp [algMul, algOne, K.one_mul, ring_mul_one, ring_mul_zero, ring_zero_mul,
        K.zero_add, ring_add_zero]
    · simp [algAdd, algE0, algE1, algE2, algOne, K.zero_add, ring_add_zero]
    · simp [algMul, algA, algB, algC, algZero, ring_mul_zero, ring_zero_mul, K.zero_add]
    · intro x y
      simp [frobForm, algMul, nakayama, K.mul_comm, K.add_assoc, K.add_comm,
        ring_add_left_comm]
    · intro x y
      rfl
    · intro x
      cases x
      rfl
    · intro x hx
      cases x
      have h0 := hx (algE0 K)
      have h1 := hx (algE1 K)
      have h2 := hx (algE2 K)
      have ha := hx (algA K)
      have hb := hx (algB K)
      have hc := hx (algC K)
      simp_all [algMul, frobForm, algE0, algE1, algE2, algA, algB, algC, algZero,
        ring_mul_zero, ring_zero_mul, K.one_mul, ring_mul_one, K.zero_add, ring_add_zero]
    · intro x hx
      cases x
      have h0 := hx (algE0 K)
      have h1 := hx (algE1 K)
      have h2 := hx (algE2 K)
      have ha := hx (algA K)
      have hb := hx (algB K)
      have hc := hx (algC K)
      simp_all [algMul, frobForm, algE0, algE1, algE2, algA, algB, algC, algZero,
        ring_mul_zero, ring_zero_mul, K.one_mul, ring_mul_one, K.zero_add, ring_add_zero]
