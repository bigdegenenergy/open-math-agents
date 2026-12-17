import OMAStatements.S_mo_49051
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_49051

namespace OMA.P_mo_49051

variable {R : Type} [CommRing R]

def P (v : R) : ℕ → R
  | 0 => 0
  | n + 1 => v ^ 2 * P v n + 1

theorem fs_cons (n : ℕ) (f : ℕ → R) :
    finSum (n + 1) f = f 0 + finSum n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    show finSum (n + 1) f + f (n + 1) = f 0 + (finSum n (fun j => f (j + 1)) + f (n + 1))
    rw [ih]; ring

theorem fs_mul (c : R) (n : ℕ) (f : ℕ → R) :
    c * finSum n f = finSum n (fun j => c * f j) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    show c * (finSum n f + f n) = finSum n (fun j => c * f j) + c * f n
    rw [← ih]; ring

theorem fs_congr (n : ℕ) (f g : ℕ → R) (hfg : ∀ j, j < n → f j = g j) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n f + f n = finSum n g + g n
    rw [ih (fun j hj => hfg j (by omega)), hfg n (by omega)]

theorem zp_nat (v w : R) (n : ℕ) : zpow v w (n : ℤ) = v ^ n := rfl

theorem zp_neg (v w : R) (n : ℕ) : zpow v w (-(n : ℤ)) = w ^ n := by
  cases n with
  | zero => show v ^ 0 = w ^ 0; simp
  | succ n => rfl

theorem zp_one (k : ℤ) : zpow (1 : R) 1 k = 1 := by
  rcases k with n | n <;> simp [zpow]

theorem vw_pow {v w : R} (h : v * w = 1) (d : ℕ) : (v * w) ^ d = 1 := by
  rw [h, one_pow]

theorem zp_succ {v w : R} (h : v * w = 1) (k : ℤ) : zpow v w (k + 1) = v * zpow v w k := by
  rcases k with n | n
  · show v ^ (n + 1) = v * v ^ n
    ring
  · rcases n with _ | n
    · show v ^ 0 = v * w ^ 1
      simp [h]
    · show w ^ (n + 1) = v * w ^ (n + 1 + 1)
      linear_combination (-(w ^ (n + 1))) * h

theorem zp_pred {v w : R} (h : v * w = 1) (k : ℤ) : zpow v w (k - 1) = w * zpow v w k := by
  have e := zp_succ h (k - 1)
  rw [sub_add_cancel] at e
  rw [e]
  linear_combination (-(zpow v w (k - 1))) * h

theorem zp_rep {v w : R} (h : v * w = 1) (d e : ℕ) (k : ℤ) (hk : (d : ℤ) + k = e) :
    zpow v w k = w ^ d * v ^ e := by
  rcases k with n | n
  · have he : e = d + n := by simp only [Int.ofNat_eq_coe] at hk; omega
    subst he
    show v ^ n = _
    linear_combination (-(v ^ n)) * vw_pow h d
  · have hd : d = e + n + 1 := by simp only [Int.negSucc_eq] at hk; omega
    subst hd
    show w ^ (n + 1) = _
    linear_combination (-(w ^ (n + 1))) * vw_pow h e

theorem R1 {v w : R} (h : v * w = 1) (n : ℕ) :
    qInt v w (n + 1) = v * qInt v w n + w ^ n := by
  unfold qInt
  show finSum n (fun j => zpow v w (((n + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ))) +
      zpow v w (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((n : ℕ) : ℤ)) =
    v * finSum n (fun j => zpow v w ((n : ℤ) - 1 - 2 * (j : ℤ))) + w ^ n
  rw [fs_mul]
  congr 1
  · apply fs_congr
    intro j _
    rw [← zp_succ h]; congr 1; push_cast; ring
  · rw [← zp_neg v w n]; congr 1; push_cast; ring

theorem R2 {v w : R} (h : v * w = 1) (n : ℕ) :
    qInt v w (n + 1) = v ^ n + w * qInt v w n := by
  unfold qInt
  rw [fs_cons, fs_mul]
  beta_reduce
  congr 1
  · rw [← zp_nat v w n]; congr 1; push_cast; ring
  · apply fs_congr
    intro j _
    rw [← zp_pred h]; congr 1; push_cast; ring

theorem H1 {v w : R} (h : v * w = 1) (k : ℕ) :
    qHalf v w (k + 1) = v ^ 2 * qHalf v w k + w ^ (2 * k) := by
  unfold qHalf
  show finSum k (fun j => zpow v w (2 * ((k + 1 : ℕ) : ℤ) - 2 - 4 * (j : ℤ))) +
      zpow v w (2 * ((k + 1 : ℕ) : ℤ) - 2 - 4 * ((k : ℕ) : ℤ)) =
    v ^ 2 * finSum k (fun j => zpow v w (2 * (k : ℤ) - 2 - 4 * (j : ℤ))) + w ^ (2 * k)
  rw [fs_mul]
  congr 1
  · apply fs_congr
    intro j _
    rw [pow_two, mul_assoc, ← zp_succ h, ← zp_succ h]; congr 1; push_cast; ring
  · rw [← zp_neg v w (2 * k)]; congr 1; push_cast; ring

theorem q0 (v w : R) : qInt v w 0 = 0 := rfl

theorem q11 (n : ℕ) : qInt (1 : R) 1 n = (n : R) := by
  induction n with
  | zero => simp [qInt, finSum]
  | succ n ih => rw [R1 (mul_one 1) n, ih]; push_cast; ring

theorem qh11 (k : ℕ) : qHalf (1 : R) 1 k = (k : R) := by
  induction k with
  | zero => simp [qHalf, finSum]
  | succ k ih => rw [H1 (mul_one 1) k, ih]; push_cast; ring

theorem sym {v w : R} (h : v * w = 1) (n : ℕ) : qInt w v n = qInt v w n := by
  have hw : w * v = 1 := by rw [mul_comm]; exact h
  induction n with
  | zero => rfl
  | succ n ih => rw [R1 hw n, R2 h n, ih]; ring

theorem Split {v w : R} (h : v * w = 1) (n : ℕ) : ∀ p : ℕ,
    qInt v w (p + n + 1) = w ^ (n + 1) * qInt v w p + v ^ (p + 1) * qInt v w n + v ^ p * w ^ n := by
  induction n with
  | zero =>
    intro p
    simp only [Nat.add_zero]
    rw [R2 h p, q0]; ring
  | succ n ih =>
    intro p
    have e := ih (p + 1)
    rw [show p + 1 + n + 1 = p + (n + 1) + 1 by omega, R2 h p] at e
    rw [e, R1 h n]; ring

theorem Key {v w : R} (h : v * w = 1) (p n : ℕ) :
    qInt v w (p + 1) * qInt v w (n + 1) = qInt v w (p + n + 1) + qInt v w p * qInt v w n := by
  rw [R2 h p, R1 h n, Split h n p]
  linear_combination (qInt v w p * qInt v w n) * h

theorem CG {v w : R} (h : v * w = 1) (n : ℕ) : ∀ m : ℕ, n ≤ m →
    qInt v w m * qInt v w n = finSum n (fun j => qInt v w (m + n - 1 - 2 * j)) := by
  induction n with
  | zero => intro m _; show qInt v w m * 0 = 0; exact mul_zero _
  | succ n ih =>
    intro m hm
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    rw [Key h p n, ih p (by omega), fs_cons]
    beta_reduce
    congr 1
    · congr 1; omega
    · apply fs_congr; intro j _; congr 1; omega

theorem qrep {v w : R} (h : v * w = 1) (n : ℕ) : qInt v w n = w ^ (n - 1) * P v n := by
  induction n with
  | zero => simp [q0, P]
  | succ n ih =>
    rw [R1 h n, ih]
    rcases n with _ | k
    · simp [P]
    · show v * (w ^ k * P v (k + 1)) + w ^ (k + 1) = w ^ (k + 1) * (v ^ 2 * P v (k + 1) + 1)
      linear_combination (-(w ^ k * v * P v (k + 1))) * h

theorem q1 {v w : R} (h : v * w = 1) : qInt v w 1 = 1 := by
  rw [R1 h 0, q0]; ring

theorem q2 {v w : R} (h : v * w = 1) : qInt v w 2 = v + w := by
  rw [R1 h 1, q1 h]; ring

theorem half {v w : R} (h : v * w = 1) (k : ℕ) : (v + w) * qHalf v w k = qInt v w (2 * k) := by
  induction k with
  | zero => show (v + w) * 0 = 0; ring
  | succ k ih =>
    rw [H1 h k, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, R1 h (2 * k + 1), R1 h (2 * k), ← ih]
    ring

theorem A2q {v w : R} (h : v * w = 1) (a b : ℕ) :
    weylDen rootA2 v w * qDimA2 v w a b = weylNum rootA2 v w a b := by
  have r1 : rhoPair rootA2 (1, 0) = 1 := by decide
  have r2 : rhoPair rootA2 (0, 1) = 1 := by decide
  have r3 : rhoPair rootA2 (1, 1) = 2 := by decide
  have e1 : domPair rootA2 a b (1, 0) = a + 1 := by
    simp [domPair, rootPair, twoRho, rootA2] <;> omega
  have e2 : domPair rootA2 a b (0, 1) = b + 1 := by
    simp [domPair, rootPair, twoRho, rootA2] <;> omega
  have e3 : domPair rootA2 a b (1, 1) = a + b + 2 := by
    simp [domPair, rootPair, twoRho, rootA2] <;> omega
  have hD : weylDen rootA2 v w = v + w := by
    show listProd [qInt v w (rhoPair rootA2 (1, 0)), qInt v w (rhoPair rootA2 (0, 1)),
      qInt v w (rhoPair rootA2 (1, 1))] = v + w
    rw [r1, r2, r3, q1 h, q2 h]; simp [listProd]
  have hN : weylNum rootA2 v w a b = qInt v w (a + 1) * qInt v w (b + 1) * qInt v w (a + b + 2) := by
    show listProd [qInt v w (domPair rootA2 a b (1, 0)), qInt v w (domPair rootA2 a b (0, 1)),
      qInt v w (domPair rootA2 a b (1, 1))] = _
    rw [e1, e2, e3]; simp [listProd]; ring
  rw [hD, hN]
  unfold qDimA2
  split_ifs with c1 c2
  · have e := half h ((a + 1) / 2)
    rw [show 2 * ((a + 1) / 2) = a + 1 by omega] at e
    rw [← e]; ring
  · have e := half h ((b + 1) / 2)
    rw [show 2 * ((b + 1) / 2) = b + 1 by omega] at e
    rw [← e]; ring
  · have e := half h ((a + b + 2) / 2)
    rw [show 2 * ((a + b + 2) / 2) = a + b + 2 by omega] at e
    rw [← e]; ring

theorem A2c (a b : ℕ) :
    2 * qDimA2 (1 : R) 1 a b = (((a + 1) * (b + 1) * (a + b + 2) : ℕ) : R) := by
  unfold qDimA2
  split_ifs with c1 c2
  · obtain ⟨k, hk⟩ : ∃ k, a + 1 = 2 * k := ⟨(a + 1) / 2, by omega⟩
    rw [show (a + 1) / 2 = k by omega, q11, q11, qh11, hk]; push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, b + 1 = 2 * k := ⟨(b + 1) / 2, by omega⟩
    rw [show (b + 1) / 2 = k by omega, q11, q11, qh11, hk]; push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, a + b + 2 = 2 * k := ⟨(a + b + 2) / 2, by omega⟩
    rw [show (a + b + 2) / 2 = k by omega, q11, q11, qh11, hk]; push_cast; ring

theorem hB2s {v w : R} (h : v * w = 1) :
    qDimB2Spinor v w = w ^ 4 * (v ^ 8 + v ^ 6 + v ^ 2 + 1) := by
  unfold qDimB2Spinor
  rw [zp_rep h 4 8 4 (by norm_num), zp_rep h 4 6 2 (by norm_num), zp_rep h 4 2 (-2) (by norm_num),
    zp_rep h 4 0 (-4) (by norm_num)]
  ring

theorem hB2v {v w : R} (h : v * w = 1) :
    qDimB2Vector v w = w ^ 6 * (v ^ 12 + v ^ 8 + v ^ 6 + v ^ 4 + 1) := by
  unfold qDimB2Vector
  rw [zp_rep h 6 12 6 (by norm_num), zp_rep h 6 8 2 (by norm_num), zp_rep h 6 4 (-2) (by norm_num),
    zp_rep h 6 0 (-6) (by norm_num)]
  linear_combination (-1 : R) * vw_pow h 6

theorem hB2a {v w : R} (h : v * w = 1) :
    qDimB2Adjoint v w = w ^ 8 * (v ^ 16 + v ^ 14 + v ^ 12 + v ^ 10 + 2 * v ^ 8 + v ^ 6 + v ^ 4 +
      v ^ 2 + 1) := by
  unfold qDimB2Adjoint
  rw [zp_rep h 8 16 8 (by norm_num), zp_rep h 8 14 6 (by norm_num), zp_rep h 8 12 4 (by norm_num),
    zp_rep h 8 10 2 (by norm_num), zp_rep h 8 6 (-2) (by norm_num), zp_rep h 8 4 (-4) (by norm_num),
    zp_rep h 8 2 (-6) (by norm_num), zp_rep h 8 0 (-8) (by norm_num)]
  linear_combination (-2 : R) * vw_pow h 8

theorem hG2f {v w : R} (h : v * w = 1) :
    qDimG2Fund v w = w ^ 10 * (v ^ 20 + v ^ 18 + v ^ 12 + v ^ 10 + v ^ 8 + v ^ 2 + 1) := by
  unfold qDimG2Fund
  rw [zp_rep h 10 20 10 (by norm_num), zp_rep h 10 18 8 (by norm_num),
    zp_rep h 10 12 2 (by norm_num), zp_rep h 10 8 (-2) (by norm_num),
    zp_rep h 10 2 (-8) (by norm_num), zp_rep h 10 0 (-10) (by norm_num)]
  linear_combination (-1 : R) * vw_pow h 10

theorem hG2a {v w : R} (h : v * w = 1) :
    qDimG2Adjoint v w = w ^ 18 * (v ^ 36 + v ^ 30 + v ^ 28 + v ^ 26 + v ^ 24 + v ^ 20 +
      2 * v ^ 18 + v ^ 16 + v ^ 12 + v ^ 10 + v ^ 8 + v ^ 6 + 1) := by
  unfold qDimG2Adjoint
  rw [zp_rep h 18 36 18 (by norm_num), zp_rep h 18 30 12 (by norm_num),
    zp_rep h 18 28 10 (by norm_num), zp_rep h 18 26 8 (by norm_num),
    zp_rep h 18 24 6 (by norm_num), zp_rep h 18 20 2 (by norm_num),
    zp_rep h 18 16 (-2) (by norm_num), zp_rep h 18 12 (-6) (by norm_num),
    zp_rep h 18 10 (-8) (by norm_num), zp_rep h 18 8 (-10) (by norm_num),
    zp_rep h 18 6 (-12) (by norm_num), zp_rep h 18 0 (-18) (by norm_num)]
  linear_combination (-2 : R) * vw_pow h 18

theorem B2part {v w : R} (h : v * w = 1) :
      weylDen rootB2 v w * qDimB2Spinor v w = weylNum rootB2 v w 1 0 ∧
      qDimB2Spinor (1 : R) 1 = 4 ∧
      weylDen rootB2 v w * qDimB2Vector v w = weylNum rootB2 v w 0 1 ∧
      qDimB2Vector (1 : R) 1 = 5 ∧
      weylDen rootB2 v w * qDimB2Adjoint v w = weylNum rootB2 v w 2 0 ∧
      qDimB2Adjoint (1 : R) 1 = 10 := by
  have hD : weylDen rootB2 v w = qInt v w 1 * qInt v w 2 * qInt v w 3 * qInt v w 4 := by
    simp [weylDen, rhoPair, rootPair, twoRho, rootB2, listProd] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hN : weylNum rootB2 v w 1 0 = qInt v w 2 * qInt v w 2 * qInt v w 4 * qInt v w 6 := by
      simp [weylNum, domPair, rootPair, twoRho, rootB2, listProd] <;> ring
    have core : qInt v w 1 * qInt v w 3 * qDimB2Spinor v w = qInt v w 2 * qInt v w 6 := by
      rw [hB2s h]; simp only [qrep h]; norm_num [P] <;> ring
    rw [hD, hN]; linear_combination (qInt v w 2 * qInt v w 4) * core
  · simp only [qDimB2Spinor, zp_one]; norm_num
  · have hN : weylNum rootB2 v w 0 1 = qInt v w 1 * qInt v w 4 * qInt v w 5 * qInt v w 6 := by
      simp [weylNum, domPair, rootPair, twoRho, rootB2, listProd] <;> ring
    have core : qInt v w 2 * qInt v w 3 * qDimB2Vector v w = qInt v w 5 * qInt v w 6 := by
      rw [hB2v h]; simp only [qrep h]; norm_num [P] <;> ring
    rw [hD, hN]; linear_combination (qInt v w 1 * qInt v w 4) * core
  · simp only [qDimB2Vector, zp_one]; norm_num
  · have hN : weylNum rootB2 v w 2 0 = qInt v w 3 * qInt v w 2 * qInt v w 5 * qInt v w 8 := by
      simp [weylNum, domPair, rootPair, twoRho, rootB2, listProd] <;> ring
    have core : qInt v w 1 * qInt v w 4 * qDimB2Adjoint v w = qInt v w 5 * qInt v w 8 := by
      rw [hB2a h]; simp only [qrep h]; norm_num [P] <;> ring
    rw [hD, hN]; linear_combination (qInt v w 2 * qInt v w 3) * core
  · simp only [qDimB2Adjoint, zp_one]; norm_num

theorem G2part {v w : R} (h : v * w = 1) :
      weylDen rootG2 v w * qDimG2Fund v w = weylNum rootG2 v w 1 0 ∧
      qDimG2Fund (1 : R) 1 = 7 ∧
      weylDen rootG2 v w * qDimG2Adjoint v w = weylNum rootG2 v w 0 1 ∧
      qDimG2Adjoint (1 : R) 1 = 14 := by
  have hD : weylDen rootG2 v w = qInt v w 1 * qInt v w 3 * qInt v w 4 * qInt v w 5 *
      qInt v w 6 * qInt v w 9 := by
    simp [weylDen, rhoPair, rootPair, twoRho, rootG2, listProd] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hN : weylNum rootG2 v w 1 0 = qInt v w 2 * qInt v w 3 * qInt v w 5 * qInt v w 7 *
        qInt v w 9 * qInt v w 12 := by
      simp [weylNum, domPair, rootPair, twoRho, rootG2, listProd] <;> ring
    have core : qInt v w 1 * qInt v w 4 * qInt v w 6 * qDimG2Fund v w =
        qInt v w 2 * qInt v w 7 * qInt v w 12 := by
      rw [hG2f h]; simp only [qrep h]; norm_num [P] <;> ring
    rw [hD, hN]; linear_combination (qInt v w 3 * qInt v w 5 * qInt v w 9) * core
  · simp only [qDimG2Fund, zp_one]; norm_num
  · have hN : weylNum rootG2 v w 0 1 = qInt v w 1 * qInt v w 6 * qInt v w 7 * qInt v w 8 *
        qInt v w 9 * qInt v w 15 := by
      simp [weylNum, domPair, rootPair, twoRho, rootG2, listProd] <;> ring
    have core : qInt v w 3 * qInt v w 4 * qInt v w 5 * qDimG2Adjoint v w =
        qInt v w 7 * qInt v w 8 * qInt v w 15 := by
      rw [hG2a h]; simp only [qrep h]; norm_num [P] <;> ring
    rw [hD, hN]; linear_combination (qInt v w 1 * qInt v w 6 * qInt v w 9) * core
  · simp only [qDimG2Adjoint, zp_one]; norm_num

end OMA.P_mo_49051

open OMA.P_mo_49051 in
theorem OMA.solution : type_of% @OMA.S_mo_49051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ v w h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      rw [zp_nat, zp_neg]
      linear_combination R2 h n - R1 h n
    · exact q11
    · exact sym h
    · intro m n hnm
      exact CG h n m hnm
  · intro R _ v w h a b
    exact ⟨A2q h a b, A2c a b⟩
  · intro R _ v w h
    exact B2part h
  · intro R _ v w h
    exact G2part h
