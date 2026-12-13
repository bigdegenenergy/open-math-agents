import OMAStatements.S_mo_157145
import Mathlib.Tactic

open OMA.S_mo_157145

namespace OMA.P_mo_157145

def P (n p : ℕ) (m : ℤ) : ℕ :=
  if p = 0 then
    if 0 ≤ m then Nat.choose (m.toNat + n) n else 0
  else if p = n then
    if m ≤ -(n : ℤ) - 1 then Nat.choose ((-m - 1).toNat) n else 0
  else 0

def Q (p : ℕ) (u v : ℤ) : ℕ :=
  if p = 0 then P 1 0 u * P 1 0 v
  else if p = 1 then P 1 0 u * P 1 1 v + P 1 1 u * P 1 0 v
  else if p = 2 then P 1 1 u * P 1 1 v
  else 0

lemma vanishP {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (∀ p, P n p m = 0) ↔ (-(n : ℤ) ≤ m ∧ m ≤ -1) := by
  constructor
  · intro h
    by_cases hp : 0 ≤ m
    · have hz := h 0
      simp [P, hp] at hz
      exact False.elim (Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ m.toNat + n)) hz)
    by_cases ht : m ≤ -(n : ℤ) - 1
    · have hz := h n
      simp only [P, if_neg (show n ≠ 0 by omega), if_pos rfl, if_pos ht] at hz
      exact False.elim (Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ (-m - 1).toNat)) hz)
    omega
  · rintro ⟨hl, hu⟩ p
    simp [P, show ¬ 0 ≤ m by omega, show ¬ m ≤ -(n : ℤ) - 1 by omega]

lemma dualZero {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    P n 0 m = P n n (-m - (n : ℤ) - 1) := by
  by_cases hm : 0 ≤ m
  · have hcast : (-(-m - (n : ℤ) - 1) - 1).toNat = m.toNat + n := by omega
    simp only [P, if_pos rfl, if_neg (show n ≠ 0 by omega), if_pos hm, hcast, if_true,
      if_pos (show -m - (n : ℤ) - 1 ≤ -(n : ℤ) - 1 by omega)]
  · simp [P, show n ≠ 0 by omega, hm,
      show ¬ -m - (n : ℤ) - 1 ≤ -(n : ℤ) - 1 by omega]

lemma dualP {n p : ℕ} (hn : 1 ≤ n) (hp : p ≤ n) (m : ℤ) :
    P n p m = P n (n - p) (-m - (n : ℤ) - 1) := by
  by_cases h0 : p = 0
  · simpa [h0] using dualZero hn m
  by_cases htop : p = n
  · subst p
    have h := (dualZero hn (-m - (n : ℤ) - 1)).symm
    rw [show -(-m - (n : ℤ) - 1) - (n : ℤ) - 1 = m by ring] at h
    simpa only [Nat.sub_self] using h
  · simp [P, h0, htop, show n - p ≠ 0 by omega, show n - p ≠ n by omega]

lemma diffP (m : ℤ) : (P 1 0 m : ℤ) - P 1 1 m = m + 1 := by
  by_cases hp : 0 ≤ m <;> by_cases ht : m ≤ -(1 : ℤ) - 1 <;>
    simp [P, hp, ht, Nat.choose_one_right] <;> omega

lemma chiQ (u v : ℤ) : (Q 0 u v : ℤ) - Q 1 u v + Q 2 u v = (u + 1) * (v + 1) := by
  rw [← diffP u, ← diffP v]
  simp [Q]
  ring

lemma vanishQ (u v : ℤ) : (∀ p, Q p u v = 0) ↔ u = -1 ∨ v = -1 := by
  constructor
  · intro h
    have hz := chiQ u v
    rw [h 0, h 1, h 2] at hz
    have hm : (u + 1) * (v + 1) = 0 := by omega
    rcases mul_eq_zero.mp hm with h | h <;> omega
  · have hz : ∀ p, P 1 p (-1) = 0 := (vanishP (n := 1) (by decide) (-1)).2 (by decide)
    rintro (rfl | rfl) p <;> simp [Q, hz]

lemma step_one {a x : ℤ} (ha : 1 ≤ a) (h : a * x = 1) : x = 1 ∧ a = 1 := by
  have hx : 1 ≤ x := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) (show x ≤ 0 by omega)
    omega
  have := mul_le_mul_of_nonneg_right ha (show 0 ≤ x by omega)
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ a by omega)
  simp_all only [one_mul, mul_one]
  omega

lemma span_bound {r : ℕ} (k : Fin (r + 1) → ℤ) (hk : StrictMono k) :
    (r : ℤ) ≤ k (Fin.last r) - k 0 := by
  have hm : Monotone (fun i : Fin (r + 1) => k i - (i.val : ℤ)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hs := hk (Fin.castSucc_lt_succ (i := i))
    change k i.castSucc - (i.val : ℤ) ≤ k i.succ - ((i.val + 1 : ℕ) : ℤ)
    omega
  have h := hm (Fin.zero_le (Fin.last r))
  change k 0 - 0 ≤ k (Fin.last r) - (r : ℤ) at h
  omega

end OMA.P_mo_157145

open OMA.P_mo_157145

theorem OMA.solution : type_of% @OMA.S_mo_157145.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨vanishQ, ?_, chiQ, ?_⟩, ?_⟩
  · intro n hn
    refine ⟨fun a b => (vanishP hn (a - b)).trans ?_, fun p m hp => dualP hn hp m⟩
    omega
  · intro n hn
    constructor
    · intro i
      change P n 0 _ = 1 ∧ ∀ p : ℕ, p ≠ 0 → P n p _ = 0
      simp only [sub_self]
      refine ⟨by simp [P], fun p hp => ?_⟩
      simp only [P, if_neg hp, if_neg (show ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 by omega), ite_self]
    · intro i j hij
      have hlt : i.val < j.val := hij
      exact (vanishP hn _).2 (by have := j.isLt; omega)
  · intro n d hn hd
    have hd' : (0 : ℤ) < d := by omega
    have gap : ∀ {r} {k : Fin r → ℤ}, _ := fun {r} {k} (h : ∀ i j : Fin r, i < j →
        ∀ p, P n p ((d : ℤ) * k i - (d : ℤ) * k j) = 0) i j (hij : i < j) => by
      have hg := (vanishP hn _).1 (h i j hij)
      have he : (d : ℤ) * (k j - k i) = (d : ℤ) * k j - (d : ℤ) * k i := by ring
      exact (show 1 ≤ (d : ℤ) * (k j - k i) ∧ (d : ℤ) * (k j - k i) ≤ n by rw [he]; omega)
    constructor
    · intro r k hk
      have hr : r ≤ n / d + 1 := by
        cases r with
        | zero => exact Nat.zero_le _
        | succ r =>
          by_cases h0 : r = 0
          · simpa [h0] using Nat.le_add_left 1 (n / d)
          have hmono : StrictMono k := by
            intro i j hij
            have h := (gap hk i j hij).1
            by_contra! hnlt
            have := mul_nonpos_of_nonneg_of_nonpos hd'.le (sub_nonpos.mpr hnlt)
            omega
          have hend : (0 : Fin (r + 1)) < Fin.last r := by change 0 < r; omega
          have hm := mul_le_mul_of_nonneg_left (span_bound k hmono) hd'.le
          have hprod : (r : ℤ) * d ≤ n := by rw [mul_comm]; exact hm.trans (gap hk 0 _ hend).2
          have hdvd := (Nat.le_div_iff_mul_le (by omega : 0 < d)).2 (by exact_mod_cast hprod)
          omega
      refine ⟨hr, ?_, ?_⟩
      · have := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
        omega
      · intro h
        rw [Nat.div_eq_of_lt h] at hr
        omega
    · refine ⟨fun i => (i.val : ℤ), ?_⟩
      intro i j hij
      have hlt : i.val < j.val := hij
      have hdiff : (j.val : ℤ) - i.val ≤ (n / d : ℕ) := by have := j.isLt; omega
      have hlo := mul_le_mul_of_nonneg_left (show 1 ≤ (j.val : ℤ) - i.val by omega) hd'.le
      have hhi := mul_le_mul_of_nonneg_left hdiff hd'.le
      have hdiv : (d : ℤ) * ((n / d : ℕ) : ℤ) ≤ n := by
        rw [mul_comm]
        exact_mod_cast Nat.div_mul_le_self n d
      apply (vanishP hn _).2
      rw [← mul_sub]
      constructor <;> nlinarith [hhi.trans hdiv]
  · intro p u v hp
    change Q p u v = Q (2 - p) (-u - 2) (-v - 2)
    have hu := dualZero (n := 1) (by decide) u
    have hv := dualZero (n := 1) (by decide) v
    have hu' := dualP (n := 1) (p := 1) (by decide) (by decide) u
    have hv' := dualP (n := 1) (p := 1) (by decide) (by decide) v
    simp only [show ∀ x : ℤ, -x - (1 : ℕ) - 1 = -x - 2 by intro x; push_cast; ring, Nat.sub_self] at *
    interval_cases p <;> simp [Q, ← hu, ← hv, ← hu', ← hv', add_comm]
  · constructor
    · intro i
      simp [Q, P]
    · intro i j hij p
      apply (vanishQ _ _).2
      fin_cases i <;> fin_cases j <;> first | contradiction | decide
  · intro a b ha hb
    have steps : ∀ {r} {k : Fin r → ℤ}, (∀ i j : Fin r, i < j → ∀ p,
        Q p ((a : ℤ) * k i - (a : ℤ) * k j) ((b : ℤ) * k i - (b : ℤ) * k j) = 0) →
        ∀ i j : Fin r, i < j → k j - k i = 1 ∧ (a = 1 ∨ b = 1) := by
      intro r k h i j hij
      rcases (vanishQ _ _).1 (h i j hij) with h | h
      · have hs := step_one (show (1 : ℤ) ≤ a by omega) (show (a : ℤ) * (k j - k i) = 1 by linarith only [h, mul_sub (a : ℤ) (k j) (k i)])
        exact ⟨hs.1, Or.inl (by omega)⟩
      · have hs := step_one (show (1 : ℤ) ≤ b by omega) (show (b : ℤ) * (k j - k i) = 1 by linarith only [h, mul_sub (b : ℤ) (k j) (k i)])
        exact ⟨hs.1, Or.inr (by omega)⟩
    constructor
    · intro r k hk
      have hr : r ≤ 2 := by
        by_contra! hh
        let i : Fin r := ⟨0, by omega⟩
        let j : Fin r := ⟨1, by omega⟩
        let l : Fin r := ⟨2, by omega⟩
        have h1 := (steps hk i j (by change 0 < 1; decide)).1
        have h2 := (steps hk j l (by change 1 < 2; decide)).1
        have h3 := (steps hk i l (by change 0 < 2; decide)).1
        omega
      refine ⟨hr, by omega, fun ha' hb' => ?_⟩
      by_contra! hh
      let i : Fin r := ⟨0, by omega⟩
      let j : Fin r := ⟨1, by omega⟩
      have h := (steps hk i j (by change 0 < 1; decide)).2
      omega
    · intro hab
      refine ⟨fun i => (i.val : ℤ), fun i j hij => (vanishQ _ _).2 ?_⟩
      have hlt : i.val < j.val := hij
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 1 := by have := j.isLt; omega
      rcases hab with rfl | rfl <;> simp [hi, hj]
