import OMAStatements.S_mo_342815
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log

open OMA.S_mo_342815

namespace OMA.P_mo_342815

def b2z (b : Bool) : ZMod 2 :=
  if b then 1 else 0

lemma b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

lemma b2z_chooseMod2 (n k : Nat) : b2z (chooseMod2 n k) = (Nat.choose n k : ZMod 2) := by
  unfold chooseMod2 b2z
  rcases Nat.mod_two_eq_zero_or_one (Nat.choose n k) with h | h
  · simp only [h]
    have hdvd : 2 ∣ Nat.choose n k := Nat.dvd_of_mod_eq_zero h
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul]
    have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
    rfl
  · simp only [h]
    have hq : Nat.choose n k = 2 * (Nat.choose n k / 2) + 1 := by omega
    rw [hq, Nat.cast_add, Nat.cast_mul]
    have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
    rfl

lemma b2z_f2Sum (n : Nat) (f : Nat → Bool) :
    b2z (f2Sum n f) = ∑ i ∈ Finset.range n, b2z (f i) := by
  induction n with
  | zero => simp [f2Sum, b2z]
  | succ n ih => rw [f2Sum, b2z_xor, ih, Finset.sum_range_succ]

lemma choose_two_mul_self_zmod (m : Nat) (hm : 0 < m) :
    (Nat.choose (2 * m) m : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    simpa [show 2 * k + 1 - k = k + 1 by omega] using
      Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
  rw [hsym, ← two_mul, Nat.cast_mul]
  have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

lemma choose_two_pow_sub_one_mod2 :
    ∀ k a : Nat, a < 2 ^ k → Nat.choose (2 ^ k - 1) a % 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ k ih =>
    intro a ha
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
      rw [Nat.pow_succ']
      omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      rw [Nat.pow_succ']
      omega
    have hlu := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (k + 1) - 1) (k := a) (p := 2)
    change Nat.choose (2 ^ (k + 1) - 1) a % 2 =
      (Nat.choose ((2 ^ (k + 1) - 1) % 2) (a % 2) *
        Nat.choose ((2 ^ (k + 1) - 1) / 2) (a / 2)) % 2 at hlu
    rw [hlu, hmod, hdiv]
    have hch1 : Nat.choose 1 (a % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    have ha2 : a / 2 < 2 ^ k := by
      rw [Nat.pow_succ'] at ha
      omega
    rw [hch1, one_mul, ih (a / 2) ha2]

lemma choose_two_pow_sub_one_zmod (k a : Nat) (ha : a < 2 ^ k) :
    (Nat.choose (2 ^ k - 1) a : ZMod 2) = 1 := by
  have h := choose_two_pow_sub_one_mod2 k a ha
  have hq : Nat.choose (2 ^ k - 1) a = 2 * (Nat.choose (2 ^ k - 1) a / 2) + 1 := by omega
  rw [hq, Nat.cast_add, Nat.cast_mul]
  have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]
  simp

lemma choose_two_pow_sub_zmod_aux (N : Nat) :
    ∀ s M j : Nat, M + j ≤ s → 1 ≤ M → M ≤ 2 ^ N → j < 2 ^ N →
      (Nat.choose (2 ^ N - M) j : ZMod 2) = (Nat.choose (M + j - 1) j : ZMod 2) := by
  intro s
  induction s with
  | zero =>
    intro M j hs hM
    omega
  | succ s ih =>
    intro M j hs hM1 hMN hj
    cases j with
    | zero => simp
    | succ j' =>
      rcases Nat.eq_or_lt_of_le hM1 with rfl | hMgt
      · have h1 := choose_two_pow_sub_one_zmod N (j' + 1) hj
        simpa [Nat.add_sub_cancel_left] using h1
      · obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
        have hM'1 : 1 ≤ M' := by omega
        have hM'N : M' ≤ 2 ^ N := by omega
        have hj' : j' < 2 ^ N := by omega
        have hsub : 2 ^ N - M' = (2 ^ N - (M' + 1)) + 1 := by omega
        have hp1 : Nat.choose (2 ^ N - M') (j' + 1) =
            Nat.choose (2 ^ N - (M' + 1)) j' + Nat.choose (2 ^ N - (M' + 1)) (j' + 1) := by
          rw [hsub, Nat.choose_succ_succ]
        have hadd : M' + 1 + (j' + 1) - 1 = (M' + j') + 1 := by omega
        have hp2 : Nat.choose (M' + 1 + (j' + 1) - 1) (j' + 1) =
            Nat.choose (M' + j') j' + Nat.choose (M' + j') (j' + 1) := by
          rw [hadd, Nat.choose_succ_succ]
        have hc1 : (Nat.choose (2 ^ N - M') (j' + 1) : ZMod 2) =
            (Nat.choose (M' + j') (j' + 1) : ZMod 2) := by
          have := ih M' (j' + 1) (by omega) hM'1 hM'N hj
          simpa [show M' + (j' + 1) - 1 = M' + j' by omega] using this
        have hc2 : (Nat.choose (2 ^ N - (M' + 1)) j' : ZMod 2) =
            (Nat.choose (M' + j') j' : ZMod 2) := by
          have := ih (M' + 1) j' (by omega) hM1 hMN hj'
          simpa [show M' + 1 + j' - 1 = M' + j' by omega] using this
        have hcast1 : (Nat.choose (2 ^ N - M') (j' + 1) : ZMod 2) =
            (Nat.choose (2 ^ N - (M' + 1)) j' : ZMod 2) +
              (Nat.choose (2 ^ N - (M' + 1)) (j' + 1) : ZMod 2) := by
          rw [hp1, Nat.cast_add]
        have hcast2 : (Nat.choose (M' + 1 + (j' + 1) - 1) (j' + 1) : ZMod 2) =
            (Nat.choose (M' + j') j' : ZMod 2) + (Nat.choose (M' + j') (j' + 1) : ZMod 2) := by
          rw [hp2, Nat.cast_add]
        rw [hc1, hc2] at hcast1
        change (Nat.choose (2 ^ N - (M' + 1)) (j' + 1) : ZMod 2) = _
        have hzz : ∀ x : ZMod 2, x + x = 0 := by decide
        rw [hcast2, hcast1, ← add_assoc, hzz, zero_add]

lemma choose_two_pow_sub_zmod (N M j : Nat) (hM1 : 1 ≤ M) (hMN : M ≤ 2 ^ N) (hj : j < 2 ^ N) :
    (Nat.choose (2 ^ N - M) j : ZMod 2) = (Nat.choose (M + j - 1) j : ZMod 2) :=
  choose_two_pow_sub_zmod_aux N (M + j) M j (le_refl _) hM1 hMN hj

lemma poly_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  have h : ((2 : Nat) : ZMod 2) = 0 := by decide
  change ((2 : Nat) : Polynomial (ZMod 2)) = 0
  rw [← Polynomial.C_eq_natCast, h, Polynomial.C_0]

lemma add_one_pow_two_pow (N : Nat) :
    ((Polynomial.X : Polynomial (ZMod 2)) + 1) ^ (2 ^ N) = Polynomial.X ^ (2 ^ N) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_mul, ih]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := poly_two_eq_zero
    calc
      (Polynomial.X ^ (2 ^ N) + 1) ^ 2
          = (Polynomial.X ^ (2 ^ N)) ^ 2 + 2 * Polynomial.X ^ (2 ^ N) * 1 + 1 ^ 2 := add_sq _ _
      _ = Polynomial.X ^ (2 ^ N * 2) + 1 := by
        rw [h2, zero_mul, zero_mul, add_zero, one_pow, ← pow_mul]
      _ = Polynomial.X ^ (2 ^ (N + 1)) + 1 := by rw [← pow_succ]

lemma coeff_X_add_one_pow_two_pow_add (N A j : Nat) (hj : j < 2 ^ N) :
    (((Polynomial.X : Polynomial (ZMod 2)) + 1) ^ (2 ^ N + A)).coeff j =
      (Nat.choose A j : ZMod 2) := by
  rw [pow_add, add_one_pow_two_pow, add_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul']
  simp [show ¬ 2 ^ N ≤ j by omega, Polynomial.coeff_X_add_one_pow]

lemma coeff_mul_X_add_one_pow_aux (x z : Polynomial (ZMod 2)) (m n : Nat) :
    ((1 + Polynomial.C x * Polynomial.X) ^ m *
        (1 + Polynomial.C z * Polynomial.X * (1 + Polynomial.C x * Polynomial.X)) ^ m).coeff n =
      ∑ c ∈ Finset.range (n + 1),
        (Nat.choose m c : Polynomial (ZMod 2)) * (Nat.choose (m + c) (n - c) : Polynomial (ZMod 2)) *
          z ^ c * x ^ (n - c) := by
  let R := Polynomial (ZMod 2)
  have hpow :
      (1 + Polynomial.C z * Polynomial.X * (1 + Polynomial.C x * Polynomial.X)) ^ m =
        ∑ c ∈ Finset.range (m + 1),
          (Polynomial.C ((Nat.choose m c : R) * z ^ c) * Polynomial.X ^ c) *
            (1 + Polynomial.C x * Polynomial.X) ^ c := by
    rw [add_comm (1 : Polynomial R), add_pow]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [one_pow, mul_one, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      Polynomial.C_mul]
    ring
  rw [hpow, Finset.mul_sum]
  have hterm : ∀ c ∈ Finset.range (m + 1),
      (1 + Polynomial.C x * Polynomial.X) ^ m *
          ((Polynomial.C ((Nat.choose m c : R) * z ^ c) * Polynomial.X ^ c) *
            (1 + Polynomial.C x * Polynomial.X) ^ c) =
        Polynomial.C ((Nat.choose m c : R) * z ^ c) * Polynomial.X ^ c *
          (1 + Polynomial.C x * Polynomial.X) ^ (m + c) := by
    intro c _
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, Polynomial.finsetSum_coeff]
  have hcoeff : ∀ c,
      (Polynomial.C ((Nat.choose m c : R) * z ^ c) * Polynomial.X ^ c *
          (1 + Polynomial.C x * Polynomial.X) ^ (m + c)).coeff n =
        if c ≤ n then
          (Nat.choose m c : R) * (Nat.choose (m + c) (n - c) : R) * z ^ c * x ^ (n - c)
        else 0 := by
    intro c
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hcn
    · have hexp : ((1 + Polynomial.C x * Polynomial.X) ^ (m + c)).coeff (n - c) =
          (Nat.choose (m + c) (n - c) : R) * x ^ (n - c) := by
        rw [add_comm (1 : Polynomial R), add_pow, Polynomial.finsetSum_coeff]
        have hsum : ∀ d ∈ Finset.range (m + c + 1),
            ((Polynomial.C x * Polynomial.X) ^ d * 1 ^ (m + c - d) *
                (Nat.choose (m + c) d : Polynomial R)).coeff (n - c) =
              if d = n - c then (Nat.choose (m + c) (n - c) : R) * x ^ (n - c) else 0 := by
          intro d _
          rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
          rw [mul_comm, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hd : d = n - c
          · subst hd; simp [mul_comm]
          · have hd' : n - c ≠ d := fun h => hd h.symm
            simp [hd, hd']
        rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
        simp only [Finset.mem_range]
        split_ifs with hle
        · rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      rw [hexp]
      ring
    · simp
  simp_rw [hcoeff]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (fun c => c ≤ n) =
      (Finset.range (n + 1)).filter (fun c => c ≤ m) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro c _
  split_ifs with hcm
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma poly_adem_identity (m n : Nat) :
    ∑ c ∈ Finset.range (n + 1),
      (Nat.choose m c : ZMod 2) • (Nat.choose (m + c) (n - c) : ZMod 2) •
        (Polynomial.X ^ (2 * c) * ((Polynomial.X : Polynomial (ZMod 2)) + 1) ^ (n - c)) =
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose m (n - k) : ZMod 2) • (Nat.choose (m + (n - k)) k : ZMod 2) •
        (Polynomial.X ^ k * ((Polynomial.X : Polynomial (ZMod 2)) + 1) ^ (2 * n - 2 * k)) := by
  let R := Polynomial (ZMod 2)
  let u : R := Polynomial.X
  have h2R : (2 : R) = 0 := poly_two_eq_zero
  have hprod : ∀ x z : R,
      (1 + Polynomial.C x * Polynomial.X) *
          (1 + Polynomial.C z * Polynomial.X * (1 + Polynomial.C x * Polynomial.X)) =
        1 + Polynomial.C (x + z) * Polynomial.X + Polynomial.C (x ^ 2 * z) * Polynomial.X ^ 3 := by
    intro x z
    have h2P : (2 : Polynomial R) = 0 := by
      have h2n : ((2 : Nat) : R) = 2 := by norm_num
      have h2p : ((2 : Nat) : Polynomial R) = 2 := by norm_num
      rw [← h2p, ← Polynomial.C_eq_natCast, h2n, h2R, Polynomial.C_0]
    calc
      (1 + Polynomial.C x * Polynomial.X) *
          (1 + Polynomial.C z * Polynomial.X * (1 + Polynomial.C x * Polynomial.X))
          = 1 + Polynomial.C (x + z) * Polynomial.X +
              (2 : Polynomial R) * (Polynomial.C (x * z) * Polynomial.X ^ 2) +
              Polynomial.C (x ^ 2 * z) * Polynomial.X ^ 3 := by
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
        ring
      _ = 1 + Polynomial.C (x + z) * Polynomial.X + Polynomial.C (x ^ 2 * z) * Polynomial.X ^ 3 := by
        rw [h2P, zero_mul, add_zero]
  let x1 : R := u + 1
  let z1 : R := u ^ 2
  let x2 : R := u
  let z2 : R := (u + 1) ^ 2
  have hsum : x1 + z1 = x2 + z2 := by
    dsimp [x1, z1, x2, z2]
    calc
      u + 1 + u ^ 2 = u + (u ^ 2 + 2 * u * 1 + 1 ^ 2) := by
        rw [h2R, zero_mul, zero_mul, add_zero, one_pow]
        ring
      _ = u + (u + 1) ^ 2 := by rw [← add_sq]
  have hmul : x1 ^ 2 * z1 = x2 ^ 2 * z2 := by
    dsimp [x1, z1, x2, z2]
    ring
  have hP :
      ((1 + Polynomial.C x1 * Polynomial.X) ^ m *
          (1 + Polynomial.C z1 * Polynomial.X * (1 + Polynomial.C x1 * Polynomial.X)) ^ m).coeff n =
      ((1 + Polynomial.C x2 * Polynomial.X) ^ m *
          (1 + Polynomial.C z2 * Polynomial.X * (1 + Polynomial.C x2 * Polynomial.X)) ^ m).coeff n := by
    rw [← mul_pow, ← mul_pow, hprod x1 z1, hprod x2 z2, hsum, hmul]
  rw [coeff_mul_X_add_one_pow_aux, coeff_mul_X_add_one_pow_aux] at hP
  have hL :
      ∑ c ∈ Finset.range (n + 1),
        (Nat.choose m c : R) * (Nat.choose (m + c) (n - c) : R) * z1 ^ c * x1 ^ (n - c) =
      ∑ c ∈ Finset.range (n + 1),
        (Nat.choose m c : ZMod 2) • (Nat.choose (m + c) (n - c) : ZMod 2) •
          (u ^ (2 * c) * (u + 1) ^ (n - c)) := by
    refine Finset.sum_congr rfl ?_
    intro c _
    dsimp [x1, z1]
    rw [← pow_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    have hnat : ∀ a : Nat, Polynomial.C (a : ZMod 2) = (a : R) := by
      intro a
      simp [Polynomial.C_eq_natCast]
    rw [hnat, hnat]
    ring
  have hR :
      ∑ c ∈ Finset.range (n + 1),
        (Nat.choose m c : R) * (Nat.choose (m + c) (n - c) : R) * z2 ^ c * x2 ^ (n - c) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose m (n - k) : ZMod 2) • (Nat.choose (m + (n - k)) k : ZMod 2) •
          (u ^ k * (u + 1) ^ (2 * n - 2 * k)) := by
    rw [← Finset.sum_range_reflect
      (fun k => (Nat.choose m (n - k) : ZMod 2) • (Nat.choose (m + (n - k)) k : ZMod 2) •
        (u ^ k * (u + 1) ^ (2 * n - 2 * k))) (n + 1)]
    refine Finset.sum_congr rfl ?_
    intro c hc
    rw [Finset.mem_range] at hc
    have hsub1 : n + 1 - 1 - c = n - c := by omega
    have hsub2 : n - (n - c) = c := by omega
    have hsub3 : 2 * n - 2 * (n - c) = 2 * c := by omega
    rw [hsub1, hsub2, hsub3]
    dsimp [x2, z2]
    rw [← pow_mul, mul_comm 2 c, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    have hnat : ∀ a : Nat, Polynomial.C (a : ZMod 2) = (a : R) := by
      intro a
      simp [Polynomial.C_eq_natCast]
    rw [hnat, hnat]
    ring
  rw [← hL, ← hR]
  exact hP

lemma adem_one (a b m : Nat) (ha0 : 0 < a) (hab : a < 2 * b) :
    (chooseMod2 m b && chooseMod2 (m + b) a) =
      f2Sum (a / 2 + 1) (fun c =>
        chooseMod2 (b - c - 1) (a - 2 * c) && chooseMod2 m c && chooseMod2 (m + c) (a + b - c)) := by
  apply b2z_inj
  rw [b2z_and, b2z_chooseMod2, b2z_chooseMod2, b2z_f2Sum]
  simp only [b2z_and, b2z_chooseMod2]
  let n := a + b
  let N := 2 * n + 1
  have ha_lt_n : a < n := by omega
  have h2n_lt : 2 * n < 2 ^ N := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  have ha_lt_pow : a < 2 ^ N := by omega
  let u : Polynomial (ZMod 2) := Polynomial.X
  have hid := poly_adem_identity m n
  have hmul := congrArg (fun p => (p * (u + 1) ^ (2 ^ N - 2 * n + 2 * a)).coeff a) hid
  simp_rw [Finset.sum_mul, Polynomial.finsetSum_coeff, smul_mul_assoc,
    Polynomial.coeff_smul, smul_eq_mul] at hmul
  have hrhs :
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose m (n - k) : ZMod 2) * ((Nat.choose (m + (n - k)) k : ZMod 2) *
          (u ^ k * (u + 1) ^ (2 * n - 2 * k) * (u + 1) ^ (2 ^ N - 2 * n + 2 * a)).coeff a) =
      (Nat.choose m b : ZMod 2) * (Nat.choose (m + b) a : ZMod 2) := by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose m (n - k) : ZMod 2) * ((Nat.choose (m + (n - k)) k : ZMod 2) *
          (u ^ k * (u + 1) ^ (2 * n - 2 * k) * (u + 1) ^ (2 ^ N - 2 * n + 2 * a)).coeff a) =
        if k = a then (Nat.choose m b : ZMod 2) * (Nat.choose (m + b) a : ZMod 2) else 0 := by
      intro k _
      by_cases hka : k = a
      · subst hka
        rw [if_pos rfl]
        rw [mul_assoc, ← pow_add, show 2 * n - 2 * k + (2 ^ N - 2 * n + 2 * k) = 2 ^ N by omega]
        rw [Polynomial.coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self]
        have h0 : ((u + 1) ^ (2 ^ N)).coeff 0 = 1 := by
          simpa using coeff_X_add_one_pow_two_pow_add N 0 0 (by omega)
        rw [h0, mul_one, show n - k = b by omega]
      · rw [if_neg hka]
        by_cases hlt : a < k
        · have h0 : (u ^ k * (u + 1) ^ (2 * n - 2 * k) *
              (u + 1) ^ (2 ^ N - 2 * n + 2 * a)).coeff a = 0 := by
            rw [mul_assoc, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
          rw [h0, mul_zero, mul_zero]
        · have hle : k < a := by omega
          have hexp : 2 * n - 2 * k + (2 ^ N - 2 * n + 2 * a) = 2 ^ N + 2 * (a - k) := by omega
          rw [mul_assoc, ← pow_add, hexp, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
          rw [coeff_X_add_one_pow_two_pow_add N (2 * (a - k)) (a - k) (by omega)]
          rw [choose_two_mul_self_zmod (a - k) (by omega), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [show a ∈ Finset.range (n + 1) from Finset.mem_range.mpr (by omega)]
  have hlhs :
      ∑ c ∈ Finset.range (n + 1),
        (Nat.choose m c : ZMod 2) * ((Nat.choose (m + c) (n - c) : ZMod 2) *
          (u ^ (2 * c) * (u + 1) ^ (n - c) * (u + 1) ^ (2 ^ N - 2 * n + 2 * a)).coeff a) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) * (Nat.choose m c : ZMod 2) *
          (Nat.choose (m + c) (a + b - c) : ZMod 2) := by
    have hterm : ∀ c ∈ Finset.range (n + 1),
        (Nat.choose m c : ZMod 2) * ((Nat.choose (m + c) (n - c) : ZMod 2) *
          (u ^ (2 * c) * (u + 1) ^ (n - c) * (u + 1) ^ (2 ^ N - 2 * n + 2 * a)).coeff a) =
        if c ≤ a / 2 then
          (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) * (Nat.choose m c : ZMod 2) *
            (Nat.choose (m + c) (a + b - c) : ZMod 2)
        else 0 := by
      intro c hc
      rw [Finset.mem_range] at hc
      by_cases hca : c ≤ a / 2
      · rw [if_pos hca]
        have h2ca : 2 * c ≤ a := by omega
        have hcb : c < b := by omega
        by_cases hnc : n + c ≤ 2 * a
        · have hexp : (n - c) + (2 ^ N - 2 * n + 2 * a) = 2 ^ N + (2 * a - n - c) := by omega
          rw [mul_assoc, ← pow_add, hexp, Polynomial.coeff_X_pow_mul', if_pos h2ca]
          rw [coeff_X_add_one_pow_two_pow_add N (2 * a - n - c) (a - 2 * c) (by omega)]
          have hlt1 : 2 * a - n - c < a - 2 * c := by omega
          have hlt2 : b - c - 1 < a - 2 * c := by omega
          rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
          simp
        · have h2a_lt : 2 * a < n + c := by omega
          let M := n + c - 2 * a
          have hM1 : 1 ≤ M := by omega
          have hMN : M ≤ 2 ^ N := by omega
          have hexp : (n - c) + (2 ^ N - 2 * n + 2 * a) = 2 ^ N - M := by omega
          rw [mul_assoc, ← pow_add, hexp, Polynomial.coeff_X_pow_mul', if_pos h2ca]
          rw [Polynomial.coeff_X_add_one_pow]
          rw [choose_two_pow_sub_zmod N M (a - 2 * c) hM1 hMN (by omega)]
          have hsub : M + (a - 2 * c) - 1 = b - c - 1 := by omega
          rw [hsub, show n - c = a + b - c by omega]
          ring
      · rw [if_neg hca]
        have ha2c : a < 2 * c := by omega
        rw [mul_assoc, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
        simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun c => c ≤ a / 2) = Finset.range (a / 2 + 1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  rw [hlhs, hrhs] at hmul
  exact hmul.symm

lemma choose_mod2_zero_of_complement :
    ∀ r x y : Nat, 0 < y % 2 ^ r → x % 2 ^ r + y % 2 ^ r = 2 ^ r - 1 →
      Nat.choose x y % 2 = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro r
  induction r with
  | zero =>
    intro x y hy _
    omega
  | succ r ih =>
    intro x y hy hsum
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hdecomp : ∀ z : Nat, z % 2 ^ (r + 1) = 2 * ((z / 2) % 2 ^ r) + z % 2 := by
      intro z
      have hz1 : z = 2 * (z / 2) + z % 2 := by omega
      have hz2 : z / 2 = 2 ^ r * ((z / 2) / 2 ^ r) + (z / 2) % 2 ^ r :=
        (Nat.div_add_mod (z / 2) (2 ^ r)).symm
      have hlt : 2 * ((z / 2) % 2 ^ r) + z % 2 < 2 ^ (r + 1) := by
        have := Nat.mod_lt (z / 2) (Nat.pos_of_ne_zero (by positivity : 2 ^ r ≠ 0))
        have := Nat.mod_lt z zero_lt_two
        rw [Nat.pow_succ']
        omega
      have hz3 : z = 2 ^ (r + 1) * ((z / 2) / 2 ^ r) + (2 * ((z / 2) % 2 ^ r) + z % 2) := by
        calc
          z = 2 * (z / 2) + z % 2 := hz1
          _ = 2 * (2 ^ r * ((z / 2) / 2 ^ r) + (z / 2) % 2 ^ r) + z % 2 := by rw [← hz2]
          _ = (2 * 2 ^ r) * ((z / 2) / 2 ^ r) + (2 * ((z / 2) % 2 ^ r) + z % 2) := by ring
          _ = 2 ^ (r + 1) * ((z / 2) / 2 ^ r) + (2 * ((z / 2) % 2 ^ r) + z % 2) := by
            rw [← Nat.pow_succ']
      conv_lhs => rw [hz3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdecomp x, hdecomp y, Nat.pow_succ'] at hsum
    have hmod : x % 2 + y % 2 = 1 := by
      have hx2 := Nat.mod_lt x zero_lt_two
      have hy2 := Nat.mod_lt y zero_lt_two
      omega
    have hdivsum : (x / 2) % 2 ^ r + (y / 2) % 2 ^ r = 2 ^ r - 1 := by omega
    have hlu := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x) (k := y) (p := 2)
    change Nat.choose x y % 2 =
      (Nat.choose (x % 2) (y % 2) * Nat.choose (x / 2) (y / 2)) % 2 at hlu
    rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
    · rw [hdecomp y, hy0, add_zero] at hy
      have hydiv : 0 < (y / 2) % 2 ^ r := by omega
      rw [hlu, Nat.mul_mod, ih (x / 2) (y / 2) hydiv hdivsum, mul_zero]
      simp
    · have hx0 : x % 2 = 0 := by omega
      rw [hlu, hx0, hy1]
      simp

lemma choose_mul_two_pow_add_mod2 :
    ∀ r X Y : Nat,
      Nat.choose (X * 2 ^ r + (2 ^ r - 1)) (Y * 2 ^ r) % 2 = Nat.choose X Y % 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro r
  induction r with
  | zero =>
    intro X Y
    simp
  | succ r ih =>
    intro X Y
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h1 : X * 2 ^ (r + 1) + (2 ^ (r + 1) - 1) = 2 * (X * 2 ^ r + (2 ^ r - 1)) + 1 := by
      have hmul : X * 2 ^ (r + 1) = 2 * (X * 2 ^ r) := by rw [Nat.pow_succ']; ring
      have hpow2 : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
      omega
    have h2 : Y * 2 ^ (r + 1) = 2 * (Y * 2 ^ r) := by
      rw [Nat.pow_succ']
      ring
    have hlu := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := X * 2 ^ (r + 1) + (2 ^ (r + 1) - 1)) (k := Y * 2 ^ (r + 1)) (p := 2)
    change Nat.choose (X * 2 ^ (r + 1) + (2 ^ (r + 1) - 1)) (Y * 2 ^ (r + 1)) % 2 =
      (Nat.choose ((X * 2 ^ (r + 1) + (2 ^ (r + 1) - 1)) % 2) ((Y * 2 ^ (r + 1)) % 2) *
        Nat.choose ((X * 2 ^ (r + 1) + (2 ^ (r + 1) - 1)) / 2) ((Y * 2 ^ (r + 1)) / 2)) % 2 at hlu
    rw [hlu, h1, h2]
    have hm1 : (2 * (X * 2 ^ r + (2 ^ r - 1)) + 1) % 2 = 1 := by omega
    have hm2 : (2 * (Y * 2 ^ r)) % 2 = 0 := by omega
    have hd1 : (2 * (X * 2 ^ r + (2 ^ r - 1)) + 1) / 2 = X * 2 ^ r + (2 ^ r - 1) := by omega
    have hd2 : (2 * (Y * 2 ^ r)) / 2 = Y * 2 ^ r := by omega
    rw [hm1, hm2, hd1, hd2, Nat.choose_zero_right, one_mul]
    exact ih X Y

def pow2Sq (d i m : Nat) : Bool :=
  if i % d == 0 then chooseMod2 m (i / d) else false

lemma pow2Sq_of_not_dvd {d i m : Nat} (h : ¬ (d ∣ i)) : pow2Sq d i m = false := by
  unfold pow2Sq
  have hne : i % d ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  simp [hne]

lemma pow2Sq_of_dvd {d i m : Nat} (h : d ∣ i) : pow2Sq d i m = chooseMod2 m (i / d) := by
  unfold pow2Sq
  have h0 : i % d = 0 := Nat.mod_eq_zero_of_dvd h
  simp [h0]

def makeUnstableSteenrodPolyPow2 (r : Nat) : UnstableSteenrodPoly (2 ^ r) where
  sq := pow2Sq (2 ^ r)
  sq_vanish_not_dvd := fun _ _ h => pow2Sq_of_not_dvd h
  sq_zero := fun m => by
    rw [pow2Sq_of_dvd (dvd_zero _), Nat.zero_div]
    unfold chooseMod2
    simp
  sq_top := fun m => by
    have hd : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    rw [pow2Sq_of_dvd (dvd_mul_left _ _), Nat.mul_div_cancel _ hd]
    unfold chooseMod2
    simp
  sq_excess := fun i m him => by
    by_cases hdvd : 2 ^ r ∣ i
    · rw [pow2Sq_of_dvd hdvd]
      rcases hdvd with ⟨q, rfl⟩
      have hd : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      rw [Nat.mul_div_cancel_left _ hd]
      have hmq : m < q := by
        by_contra hle
        have hqle : q ≤ m := by omega
        have : q * 2 ^ r ≤ m * 2 ^ r := Nat.mul_le_mul_right _ hqle
        rw [mul_comm (2 ^ r) q] at him
        omega
      unfold chooseMod2
      rw [Nat.choose_eq_zero_of_lt hmq]
      rfl
    · exact pow2Sq_of_not_dvd hdvd
  cartan := fun k m1 m2 => by
    let d := 2 ^ r
    have hd : 0 < d := Nat.pos_of_ne_zero (by positivity)
    apply b2z_inj
    rw [b2z_f2Sum]
    simp_rw [b2z_and]
    by_cases hdk : d ∣ k
    · rcases hdk with ⟨q, rfl⟩
      rw [mul_comm d q, pow2Sq_of_dvd (dvd_mul_left d q), Nat.mul_div_cancel q hd, b2z_chooseMod2]
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m1.choose i * m2.choose j)]
      rw [Nat.cast_sum]
      have hfilter :
          ∑ i ∈ Finset.range (q * d + 1), b2z (pow2Sq d i m1) * b2z (pow2Sq d (q * d - i) m2) =
          ∑ i ∈ (Finset.range (q * d + 1)).filter (fun i => d ∣ i),
            b2z (pow2Sq d i m1) * b2z (pow2Sq d (q * d - i) m2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro i _
        split_ifs with hi
        · rfl
        · rw [pow2Sq_of_not_dvd hi]
          simp [b2z]
      rw [hfilter]
      refine Finset.sum_bij (fun p _ => p * d) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_range] at hp
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hp)), dvd_mul_left d p⟩
      · intro p1 _ p2 _ heq
        exact Nat.mul_right_cancel hd heq
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi.2 with ⟨p, rfl⟩
        refine ⟨p, Finset.mem_range.mpr ?_, mul_comm p d⟩
        have hle : d * p ≤ q * d := by omega
        rw [mul_comm d p] at hle
        have := Nat.le_of_mul_le_mul_right hle hd
        omega
      · intro p hp
        rw [Finset.mem_range] at hp
        have hpd_le : p * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
        have hsub : q * d - p * d = (q - p) * d := (Nat.sub_mul q p d).symm
        rw [pow2Sq_of_dvd (dvd_mul_left d p), hsub, pow2Sq_of_dvd (dvd_mul_left d (q - p)),
          Nat.mul_div_cancel p hd, Nat.mul_div_cancel (q - p) hd,
          b2z_chooseMod2, b2z_chooseMod2, Nat.cast_mul]
    · rw [pow2Sq_of_not_dvd hdk]
      symm
      rw [Finset.sum_eq_zero]
      · rfl
      · intro i hi
        rw [Finset.mem_range] at hi
        by_cases hdi : d ∣ i
        · have hnd : ¬ (d ∣ k - i) := by
            intro hdk_i
            apply hdk
            have hadd : i + (k - i) = k := by omega
            rw [← hadd]
            exact dvd_add hdi hdk_i
          rw [pow2Sq_of_not_dvd hnd]
          simp [b2z]
        · rw [pow2Sq_of_not_dvd hdi]
          simp [b2z]
  adem := fun a b m ha0 hab => by
    let d := 2 ^ r
    have hd : 0 < d := Nat.pos_of_ne_zero (by positivity)
    by_cases hda : d ∣ a
    · by_cases hdb : d ∣ b
      · rcases hda with ⟨A, rfl⟩
        rcases hdb with ⟨B, rfl⟩
        rw [mul_comm d A] at ha0 hab ⊢
        rw [mul_comm d B] at hab ⊢
        have hA0 : 0 < A := by
          by_contra h
          have h0 : A = 0 := by omega
          subst h0
          simp at ha0
        have hAB : A < 2 * B := by
          by_contra h
          have hle : 2 * B ≤ A := by omega
          have hmul := Nat.mul_le_mul_right d hle
          have h2B : (2 * B) * d = 2 * (B * d) := by ring
          omega
        apply b2z_inj
        rw [b2z_and, pow2Sq_of_dvd (dvd_mul_left d B), pow2Sq_of_dvd (dvd_mul_left d A),
          Nat.mul_div_cancel B hd, Nat.mul_div_cancel A hd, ← b2z_and,
          adem_one A B m hA0 hAB, b2z_f2Sum, b2z_f2Sum]
        have hfilter :
            ∑ c ∈ Finset.range (A * d / 2 + 1),
              b2z (chooseMod2 (B * d - c - 1) (A * d - 2 * c) &&
                pow2Sq d c m && pow2Sq d (A * d + B * d - c) (m + c / d)) =
            ∑ c ∈ (Finset.range (A * d / 2 + 1)).filter (fun c => d ∣ c),
              b2z (chooseMod2 (B * d - c - 1) (A * d - 2 * c) &&
                pow2Sq d c m && pow2Sq d (A * d + B * d - c) (m + c / d)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro c _
          split_ifs with hc
          · rfl
          · rw [pow2Sq_of_not_dvd hc]
            simp [b2z]
        rw [hfilter]
        refine Finset.sum_bij (fun C _ => C * d) ?_ ?_ ?_ ?_
        · intro C hC
          rw [Finset.mem_range] at hC
          rw [Finset.mem_filter, Finset.mem_range]
          have h2C : 2 * C ≤ A := by omega
          have hCd : 2 * (C * d) ≤ A * d := by
            calc
              2 * (C * d) = (2 * C) * d := by ring
              _ ≤ A * d := Nat.mul_le_mul_right d h2C
          exact ⟨by omega, dvd_mul_left d C⟩
        · intro C1 _ C2 _ heq
          exact Nat.mul_right_cancel hd heq
        · intro c hc
          rw [Finset.mem_filter, Finset.mem_range] at hc
          rcases hc.2 with ⟨C, rfl⟩
          refine ⟨C, Finset.mem_range.mpr ?_, mul_comm C d⟩
          have h2Cd : 2 * (d * C) ≤ A * d := by omega
          have h2C : 2 * C ≤ A := by
            have : (2 * C) * d ≤ A * d := by linarith
            exact Nat.le_of_mul_le_mul_right this hd
          omega
        · intro C hC
          rw [Finset.mem_range] at hC
          have hCB : C < B := by omega
          have h2CA : 2 * C ≤ A := by omega
          have hsub1 : B * d - C * d - 1 = (B - C - 1) * d + (d - 1) := by
            have : (B - C) * d = (B - C - 1) * d + d := by
              rw [← Nat.add_one_mul, show B - C - 1 + 1 = B - C by omega]
            rw [← Nat.sub_mul]
            omega
          have hsub2 : A * d - 2 * (C * d) = (A - 2 * C) * d := by
            rw [show 2 * (C * d) = (2 * C) * d by ring, ← Nat.sub_mul]
          have hsub3 : A * d + B * d - C * d = (A + B - C) * d := by
            rw [← Nat.add_mul, ← Nat.sub_mul]
          rw [pow2Sq_of_dvd (dvd_mul_left d C), hsub3, pow2Sq_of_dvd (dvd_mul_left d (A + B - C)),
            Nat.mul_div_cancel C hd, Nat.mul_div_cancel (A + B - C) hd]
          simp only [b2z_and, b2z_chooseMod2]
          rw [hsub1, hsub2]
          have hmod := choose_mul_two_pow_add_mod2 r (B - C - 1) (A - 2 * C)
          have hz : (Nat.choose ((B - C - 1) * 2 ^ r + (2 ^ r - 1)) ((A - 2 * C) * 2 ^ r) : ZMod 2) =
              (Nat.choose (B - C - 1) (A - 2 * C) : ZMod 2) := by
            rw [← b2z_chooseMod2, ← b2z_chooseMod2]
            congr 1
            unfold chooseMod2
            rw [hmod]
          rw [hz]
      · rw [pow2Sq_of_not_dvd hdb, Bool.false_and]
        symm
        apply b2z_inj
        rw [b2z_f2Sum, Finset.sum_eq_zero]
        · rfl
        · intro c hc
          rw [Finset.mem_range] at hc
          by_cases hdc : d ∣ c
          · by_cases hdabc : d ∣ a + b - c
            · exfalso
              apply hdb
              have hc_le : c ≤ a + b := by omega
              have hsum : (a + b - c) + c = a + b := by omega
              have hdab : d ∣ a + b := hsum ▸ dvd_add hdabc hdc
              have := Nat.dvd_sub hdab hda
              simpa [Nat.add_sub_cancel_left] using this
            · rw [pow2Sq_of_not_dvd hdabc]
              simp [b2z]
          · rw [pow2Sq_of_not_dvd hdc]
            simp [b2z]
    · have hlhs : (pow2Sq d b m && pow2Sq d a (m + b / d)) = false := by
        rw [pow2Sq_of_not_dvd hda, Bool.and_false]
      rw [hlhs]
      symm
      apply b2z_inj
      rw [b2z_f2Sum, Finset.sum_eq_zero]
      · rfl
      · intro c hc
        rw [Finset.mem_range] at hc
        by_cases hdc : d ∣ c
        · by_cases hdabc : d ∣ a + b - c
          · have hc_le : c < b := by omega
            have hsum : (a + b - c) + c = a + b := by omega
            have hdab : d ∣ a + b := hsum ▸ dvd_add hdabc hdc
            rcases hdc with ⟨qc, rfl⟩
            rcases hdab with ⟨S, hS⟩
            have hmod_a : 0 < (a - 2 * (d * qc)) % d := by
              have h1 : a - 2 * (d * qc) + (2 * qc) * d = a := by
                have : 2 * (d * qc) = (2 * qc) * d := by ring
                omega
              have hlt : 0 < a % d := Nat.pos_of_ne_zero (fun h0 => hda (Nat.dvd_of_mod_eq_zero h0))
              have hmod_eq : (a - 2 * (d * qc)) % d = a % d := by
                conv_rhs => rw [← h1, Nat.add_mul_mod_self_right]
              rw [hmod_eq]
              exact hlt
            have hcomp : (b - d * qc - 1) % d + (a - 2 * (d * qc)) % d = d - 1 := by
              have h1 : a - 2 * (d * qc) + (2 * qc) * d = a := by
                have : 2 * (d * qc) = (2 * qc) * d := by ring
                omega
              have hmod_eq : (a - 2 * (d * qc)) % d = a % d := by
                conv_rhs => rw [← h1, Nat.add_mul_mod_self_right]
              rw [hmod_eq]
              have hr_pos : 0 < a % d := Nat.pos_of_ne_zero (fun h0 => hda (Nat.dvd_of_mod_eq_zero h0))
              have hr_lt : a % d < d := Nat.mod_lt a hd
              have ha_div : a = (a / d) * d + a % d := by
                rw [mul_comm]
                exact (Nat.div_add_mod a d).symm
              have hS_eq : a + b = S * d := by rw [hS, mul_comm]
              have hS_ge : a / d + qc + 1 ≤ S := by
                by_contra hlt
                have hSle : S ≤ a / d + qc := by omega
                have hSd : S * d ≤ (a / d + qc) * d := Nat.mul_le_mul_right d hSle
                rw [Nat.add_mul, mul_comm qc d] at hSd
                have : d * qc + 1 ≤ b := by omega
                omega
              have hb_sub : b - d * qc - 1 = (S - (a / d + qc + 1)) * d + (d - 1 - a % d) := by
                have hmul : (S - (a / d + qc + 1)) * d + d = (S - (a / d + qc)) * d := by
                  rw [← Nat.add_one_mul, show S - (a / d + qc + 1) + 1 = S - (a / d + qc) by omega]
                have hsubm : (S - (a / d + qc)) * d = S * d - (a / d) * d - qc * d := by
                  rw [Nat.sub_mul, Nat.add_mul]
                  omega
                have hqc : d * qc = qc * d := mul_comm d qc
                omega
              have hmod_b : (b - d * qc - 1) % d = d - 1 - a % d := by
                rw [hb_sub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod_b]
              omega
            have hzero := choose_mod2_zero_of_complement r (b - d * qc - 1) (a - 2 * (d * qc)) hmod_a hcomp
            have hfalse : chooseMod2 (b - d * qc - 1) (a - 2 * (d * qc)) = false := by
              unfold chooseMod2
              rw [hzero]
              rfl
            rw [hfalse]
            simp [b2z]
          · rw [pow2Sq_of_not_dvd hdabc]
            simp [b2z]
        · rw [pow2Sq_of_not_dvd hdc]
          simp [b2z]

lemma not_isPowTwo_exists_log {n : Nat} (hn : 1 ≤ n) (hnp : ¬ ∃ r : Nat, n = 2 ^ r) :
    ∃ k : Nat, 1 ≤ k ∧ 2 ^ k < n ∧ n < 2 ^ (k + 1) := by
  let k := Nat.log 2 n
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hne : n ≠ 2 ^ k := fun heq => hnp ⟨k, heq⟩
  have hlt1 : 2 ^ k < n := lt_of_le_of_ne hle hne.symm
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hlt1 hlt
    omega
  exact ⟨k, hk1, hlt1, hlt⟩

lemma steenrod_poly_only_pow2 {d : Nat} (hd : 1 ≤ d) (hne : Nonempty (UnstableSteenrodPoly d)) :
    ∃ r : Nat, d = 2 ^ r := by
  by_contra hnp
  rcases hne with ⟨S⟩
  obtain ⟨k, _, hlt1, hlt2⟩ := not_isPowTwo_exists_log hd hnp
  let b := 2 ^ k
  let a := d - 2 ^ k
  have ha0 : 0 < a := by omega
  have hab : a < 2 * b := by
    have : d < 2 * 2 ^ k := by
      rw [Nat.pow_succ'] at hlt2
      exact hlt2
    omega
  have hadem := S.adem a b 1 ha0 hab
  have hndb : ¬ (d ∣ b) := fun hdvd =>
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) hdvd
    by omega
  rw [S.sq_vanish_not_dvd b 1 hndb, Bool.false_and] at hadem
  have hrhs :
      f2Sum (a / 2 + 1) (fun c =>
        chooseMod2 (b - c - 1) (a - 2 * c) && S.sq c 1 && S.sq (a + b - c) (1 + c / d)) = true := by
    apply b2z_inj
    rw [b2z_f2Sum]
    have hterm : ∀ c ∈ Finset.range (a / 2 + 1),
        b2z (chooseMod2 (b - c - 1) (a - 2 * c) && S.sq c 1 && S.sq (a + b - c) (1 + c / d)) =
          if c = 0 then 1 else 0 := by
      intro c hc
      rw [Finset.mem_range] at hc
      by_cases hc0 : c = 0
      · subst hc0
        rw [if_pos rfl]
        simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_div, Nat.add_zero]
        have habd : a + b = 1 * d := by omega
        rw [habd, S.sq_zero 1, S.sq_top 1, Bool.and_true, Bool.and_true]
        have hch := choose_two_pow_sub_one_mod2 k a (by
          rw [Nat.pow_succ'] at hlt2
          omega)
        have hct : chooseMod2 (b - 1) a = true := by
          unfold chooseMod2
          change (Nat.choose (2 ^ k - 1) a % 2 == 1) = true
          rw [hch]
          rfl
        rw [hct]
        rfl
      · rw [if_neg hc0]
        have hcd : ¬ (d ∣ c) := by
          intro hdvd
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd
          omega
        rw [S.sq_vanish_not_dvd c 1 hcd, Bool.and_false, Bool.false_and]
        rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
    rfl
  rw [hrhs] at hadem
  exact Bool.false_ne_true hadem

lemma wuModKill_eq_ite {n i j : Nat} (hj2 : 2 ≤ j) (hj2n : j < 2 * n) (hij : i ≤ j) :
    wuModKill n i j = if i + j = 2 * n then chooseMod2 (j - 1) i else false := by
  unfold wuModKill
  apply b2z_inj
  rw [b2z_f2Sum]
  have hterm : ∀ t ∈ Finset.range (i + 1),
      b2z (wuCoeff i j t && bsoGenModKill n (i - t) && bsoGenModKill n (j + t)) =
        if t = i then (if i + j = 2 * n then b2z (chooseMod2 (j - 1) i) else 0) else 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    by_cases hti : t = i
    · subst hti
      rw [if_pos rfl, Nat.sub_self]
      have h0 : bsoGenModKill n 0 = true := by
        unfold bsoGenModKill
        simp
      rw [h0, Bool.and_true]
      by_cases heq : t + j = 2 * n
      · have hjt : bsoGenModKill n (j + t) = true := by
          unfold bsoGenModKill
          have hne0 : j + t ≠ 0 := by omega
          have heq' : j + t = 2 * n := by omega
          simp [hne0, heq']
        have ht0 : t ≠ 0 := by omega
        unfold wuCoeff
        rw [hjt, if_neg ht0, show j - t + t - 1 = j - 1 by omega, Bool.and_true, if_pos heq]
      · have hjt : bsoGenModKill n (j + t) = false := by
          unfold bsoGenModKill
          have hne0 : j + t ≠ 0 := by omega
          have heq' : j + t ≠ 2 * n := by omega
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨hne0, heq'⟩
        rw [hjt, Bool.and_false, if_neg heq]
        rfl
    · rw [if_neg hti]
      have hit_pos : 0 < i - t := by omega
      have hit_lt : i - t < 2 * n := by omega
      have hfalse : bsoGenModKill n (i - t) = false := by
        unfold bsoGenModKill
        have h1 : i - t ≠ 0 := by omega
        have h2 : i - t ≠ 2 * n := by omega
        simp [h1, h2]
      rw [hfalse, Bool.and_false, Bool.false_and]
      rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  split_ifs <;> rfl

lemma exists_zero_bit_of_lt_two_pow_sub_one :
    ∀ k X : Nat, X < 2 ^ k - 1 → ∃ c < k, (X / 2 ^ c) % 2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro X hX
    simp at hX
  | succ k ih =>
    intro X hX
    rcases Nat.mod_two_eq_zero_or_one X with h0 | h1
    · exact ⟨0, Nat.succ_pos _, by simpa using h0⟩
    · have hX2 : X / 2 < 2 ^ k - 1 := by
        rw [Nat.pow_succ'] at hX
        omega
      obtain ⟨c, hc, hdiv⟩ := ih (X / 2) hX2
      refine ⟨c + 1, Nat.succ_lt_succ hc, ?_⟩
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact hdiv

lemma choose_two_pow_mod2 :
    ∀ c X : Nat, 2 ^ c ≤ X → (X / 2 ^ c) % 2 = 1 → Nat.choose X (2 ^ c) % 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro c
  induction c with
  | zero =>
    intro X _ hmod
    simpa using hmod
  | succ c ih =>
    intro X hle hmod
    have hlu := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := X) (k := 2 ^ (c + 1)) (p := 2)
    change Nat.choose X (2 ^ (c + 1)) % 2 =
      (Nat.choose (X % 2) ((2 ^ (c + 1)) % 2) * Nat.choose (X / 2) ((2 ^ (c + 1)) / 2)) % 2 at hlu
    have hm : (2 ^ (c + 1)) % 2 = 0 := by
      rw [Nat.pow_succ']
      omega
    have hd : (2 ^ (c + 1)) / 2 = 2 ^ c := by
      rw [Nat.pow_succ']
      omega
    have hle2 : 2 ^ c ≤ X / 2 := by
      rw [Nat.pow_succ'] at hle
      omega
    have hmod2 : ((X / 2) / 2 ^ c) % 2 = 1 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact hmod
    rw [hlu, hm, hd, Nat.choose_zero_right, one_mul]
    exact ih (X / 2) hle2 hmod2

lemma isWuInvariant_iff (n : Nat) (hn : 1 ≤ n) :
    IsWuInvariantKillIdeal n ↔ ∃ r : Nat, 1 ≤ r ∧ 2 * n = 2 ^ r := by
  constructor
  · intro hwu
    by_contra hnp
    have hnp_n : ¬ ∃ r : Nat, n = 2 ^ r := by
      rintro ⟨r, hr⟩
      apply hnp
      refine ⟨r + 1, Nat.succ_pos _, ?_⟩
      rw [hr, Nat.pow_succ']
    obtain ⟨k, hk1, hlt1, hlt2⟩ := not_isPowTwo_exists_log hn hnp_n
    let X := 2 * n - 1
    have hX_ge : 2 ^ (k + 1) ≤ X := by
      rw [Nat.pow_succ']
      omega
    have hX_lt : X < 2 ^ (k + 2) - 1 := by
      rw [Nat.pow_succ'] at hlt2 ⊢
      omega
    obtain ⟨c, hc_lt, hbit⟩ := exists_zero_bit_of_lt_two_pow_sub_one (k + 2) X hX_lt
    have hc_le : c ≤ k := by
      by_contra hc_gt
      have hc_eq : c = k + 1 := by omega
      subst hc_eq
      have hX_lt2 : X < 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ'] at hlt2
        omega
      have hdiv1 : X / 2 ^ (k + 1) = 1 :=
        Nat.div_eq_of_lt_le (by simpa only [one_mul] using hX_ge) hX_lt2
      rw [hdiv1] at hbit
      simp at hbit
    have h2c_le : 2 ^ c ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hc_le
    let i := 2 ^ c
    let j := 2 * n - i
    have hi_le : i ≤ n - 1 := by omega
    have hn3 : 3 ≤ n := by
      have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      omega
    have hj2 : 2 ≤ j := by omega
    have hj2n : j < 2 * n := by
      have : 1 ≤ i := Nat.one_le_two_pow
      omega
    have hij : i ≤ j := by omega
    have hwu_ij := hwu j i hj2 hj2n hij
    rw [wuModKill_eq_ite hj2 hj2n hij, if_pos (by omega)] at hwu_ij
    have hX_sub : j - 1 = X - 2 ^ c := by omega
    have hi_pos : 0 < 2 ^ c := Nat.pos_of_ne_zero (by positivity)
    have hdiv_ge1 : 1 ≤ X / 2 ^ c := Nat.div_pos (by omega) hi_pos
    have hdiv_sub : (X - 2 ^ c) / 2 ^ c = X / 2 ^ c - 1 := by
      have hX_eq : X = 2 ^ c * (X / 2 ^ c) + X % 2 ^ c := (Nat.div_add_mod X (2 ^ c)).symm
      have hsub_eq : X - 2 ^ c = 2 ^ c * (X / 2 ^ c - 1) + X % 2 ^ c := by
        have hmul_eq : 2 ^ c * (X / 2 ^ c) = 2 ^ c * (X / 2 ^ c - 1) + 2 ^ c := by
          rw [← Nat.mul_add_one, show X / 2 ^ c - 1 + 1 = X / 2 ^ c by omega]
        conv_lhs => rw [hX_eq, hmul_eq]
        omega
      rw [hsub_eq, Nat.mul_add_div hi_pos, Nat.div_eq_of_lt (Nat.mod_lt X hi_pos), add_zero]
    have hdiv_ge2 : 2 ≤ X / 2 ^ c := by omega
    have hle_sub : 2 ^ c ≤ X - 2 ^ c := by
      have : 2 * 2 ^ c ≤ X := by omega
      omega
    have hmod_sub : ((X - 2 ^ c) / 2 ^ c) % 2 = 1 := by
      rw [hdiv_sub]
      omega
    have hch := choose_two_pow_mod2 c (X - 2 ^ c) hle_sub hmod_sub
    rw [← hX_sub] at hch
    dsimp only [i] at hwu_ij
    simp [chooseMod2, hch] at hwu_ij
  · rintro ⟨r, hr1, hr2⟩ j i hj2 hj2n hij
    rw [wuModKill_eq_ite hj2 hj2n hij]
    split_ifs with heq
    · have hi_pos : 0 < i := by omega
      have hi_lt : i < 2 ^ r := by omega
      have hmod_i : 0 < i % 2 ^ r := by
        rw [Nat.mod_eq_of_lt hi_lt]
        exact hi_pos
      have hj_lt : j - 1 < 2 ^ r := by omega
      have hcomp : (j - 1) % 2 ^ r + i % 2 ^ r = 2 ^ r - 1 := by
        rw [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hi_lt]
        omega
      have hzero := choose_mod2_zero_of_complement r (j - 1) i hmod_i hcomp
      simp [chooseMod2, hzero]
    · rfl

end OMA.P_mo_342815

theorem OMA.solution : type_of% @OMA.S_mo_342815.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    constructor
    · exact OMA.P_mo_342815.steenrod_poly_only_pow2 hd
    · rintro ⟨r, rfl⟩
      exact ⟨OMA.P_mo_342815.makeUnstableSteenrodPolyPow2 r⟩
  · exact OMA.P_mo_342815.isWuInvariant_iff
  · refine ⟨by decide, ?_⟩
    intro hne
    obtain ⟨r, hr⟩ := OMA.P_mo_342815.steenrod_poly_only_pow2 (d := 6) (by decide) hne
    have : r < 3 ∨ 3 ≤ r := Nat.lt_or_ge r 3
    rcases this with hrlt | hrge
    · interval_cases r <;> simp at hr
    · have h8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hrge
      omega
