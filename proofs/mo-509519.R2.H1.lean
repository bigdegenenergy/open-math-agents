import OMAReductions.R_mo_509519_R2

/- Credit: @bigdegenenergy -/

open OMA.S_mo_509519 (gap IsRecord)

private theorem next_prime {i p q : ℕ} (hi : Nat.nth Nat.Prime i = p)
    (hpq : p < q) (hq : Nat.Prime q)
    (h : ∀ k : Fin (q - p - 1), ¬ Nat.Prime (p + 1 + k.val)) :
    Nat.nth Nat.Prime (i + 1) = q := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← hi]
    exact hmono (Nat.lt_succ_self i)
  have hle : Nat.nth Nat.Prime (i + 1) ≤ q := by
    by_contra! hn
    have := Nat.le_nth_of_lt_nth_succ hn hq
    omega
  by_contra hn
  have hk : Nat.nth Nat.Prime (i + 1) - (p + 1) < q - p - 1 := by omega
  have hc := h ⟨_, hk⟩
  apply hc
  change Nat.Prime (p + 1 + (Nat.nth Nat.Prime (i + 1) - (p + 1)))
  rw [show p + 1 + (Nat.nth Nat.Prime (i + 1) - (p + 1)) =
    Nat.nth Nat.Prime (i + 1) by omega]
  exact Nat.prime_nth_prime _

-- The prefix extends two primes past 1000 so that both gaps are covered.
private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
   907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013]

private def adjacent (p q : ℕ) : Prop :=
  p < q ∧ Nat.Prime q ∧ ∀ k : Fin (q - p - 1), ¬ Nat.Prime (p + 1 + k.val)

local instance (n : ℕ) : Decidable (Nat.Prime n) := Nat.decidablePrime' n

private instance : DecidableRel adjacent := fun p q => by
  unfold adjacent
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem primes_chain : primes.IsChain adjacent := by decide +kernel

private theorem nth_eq_table (i : ℕ) (hi : i < primes.length) :
    Nat.nth Nat.Prime i = primes.getD i 0 := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two
  | succ i ih =>
    have hi' : i < primes.length := Nat.lt_of_succ_lt hi
    have h := List.isChain_iff_getElem.mp primes_chain i hi
    rw [← List.getD_eq_getElem _ 0 hi', ← List.getD_eq_getElem _ 0 hi] at h
    exact next_prime (ih hi') h.1 h.2.1 h.2.2

private def tableGap (i : ℕ) : ℕ := primes.getD (i + 1) 0 - primes.getD i 0

private theorem gap_eq_table (i : ℕ) (hi : i + 1 < primes.length) : gap i = tableGap i := by
  unfold gap tableGap
  rw [nth_eq_table (i + 1) hi, nth_eq_table i (Nat.lt_of_succ_lt hi)]

-- Candidate witness against a new record: the most recent earlier record.
private def earlier (i : ℕ) : ℕ :=
  if i ≤ 3 then 1 else if i ≤ 8 then 3 else if i ≤ 23 then 8 else
    if i ≤ 29 then 23 else if i ≤ 98 then 29 else if i ≤ 153 then 98 else 153

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bounded_compare : ∀ i : Fin 168, 2 ≤ i.val →
    tableGap (i.val + 1) ≤ tableGap i.val ∨
    (earlier i.val < i.val ∧ tableGap i.val ≤ tableGap (earlier i.val)) := by decide +kernel

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_mo_509519_R2.H1 := by
  intro i hi hbound hrec
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlo : 2 ≤ i := by
    by_contra! h
    have hn := hmono.monotone (show i ≤ 1 by omega)
    rw [Nat.nth_prime_one_eq_three] at hn
    omega
  have h1009 : Nat.nth Nat.Prime 168 = 1009 := nth_eq_table 168 (by decide)
  have hhi : i < 168 := by
    by_contra! h
    have hn := hmono.monotone h
    rw [h1009] at hn
    omega
  have hlen : primes.length = 170 := by decide
  rw [gap_eq_table (i + 1) (by omega), gap_eq_table i (by omega)]
  have hc : tableGap (i + 1) ≤ tableGap i ∨
      (earlier i < i ∧ tableGap i ≤ tableGap (earlier i)) := bounded_compare ⟨i, hhi⟩ hlo
  rcases hc with h | ⟨hj, hle⟩
  · exact h
  · have hlt := hrec (earlier i) hj
    rw [gap_eq_table (earlier i) (by omega), gap_eq_table i (by omega)] at hlt
    exact False.elim ((not_lt_of_ge hle) hlt)
