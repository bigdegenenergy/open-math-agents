import OMAStatements.S_mo_340152
import Mathlib.NumberTheory.PowModTotient

open OMA.S_mo_340152

namespace OMA.P_mo_340152

lemma padicInt_ext {p : Nat} {a b : PadicInt p} (h : ∀ n, a.digit n = b.digit n) : a = b := by
  cases a
  cases b
  congr
  funext n
  exact h n

lemma zMul_assoc {p : Nat} (hp : 2 ≤ p) (a b c : PadicInt p) :
    zMul hp (zMul hp a b) c = zMul hp a (zMul hp b c) := by
  apply padicInt_ext
  intro n
  simp only [zMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

lemma zMul_one {p : Nat} (hp : 2 ≤ p) (a : PadicInt p) : zMul hp a (zOne p hp) = a := by
  apply padicInt_ext
  intro n
  simp only [zMul, zOne, zOfNat]
  rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt (a.lt_pow n)]

lemma zPow_add {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) (a b : Nat) :
    zPow hp x (a + b) = zMul hp (zPow hp x a) (zPow hp x b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, zPow]
    exact (zMul_one hp (zPow hp x a)).symm
  | succ b ih =>
    rw [← Nat.add_assoc, zPow, ih, zPow, zMul_assoc]

lemma zPow_digit {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) (a n : Nat) :
    (zPow hp x a).digit n = x.digit n ^ a % p ^ n := by
  induction a with
  | zero =>
    simp only [zPow, zOne, zOfNat, Nat.pow_zero]
  | succ a ih =>
    simp only [zPow, zMul, ih, Nat.mod_mul_mod, Nat.pow_succ]

lemma digit_mod_p {p : Nat} (x : PadicInt p) {n : Nat} (hn : 1 ≤ n) :
    x.digit n % p = x.digit 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hlt := x.lt_pow 1
      rw [Nat.pow_one] at hlt
      exact Nat.mod_eq_of_lt hlt
    | succ m =>
      have hk : 1 ≤ m + 1 := by omega
      have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
      rw [← ih hk, ← x.compat (m + 1), Nat.mod_mod_of_dvd _ hdvd]

lemma digit_coprime_pow {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) (hx : IsPadicUnit p x)
    {n : Nat} (hn : 1 ≤ n) : Nat.Coprime (x.digit n) (p ^ n) := by
  rw [Nat.coprime_pow_right_iff hn, Nat.Coprime]
  rw [Nat.gcd_comm, Nat.gcd_rec, digit_mod_p x hn]
  exact hx

lemma totient_pow_eq {p : Nat} (hp : IsPrimeNat p) {n : Nat} (hn : 1 ≤ n) :
    Nat.totient (p ^ n) = totientPow p n := by
  rw [Nat.totient_prime_pow (Nat.prime_def.mpr hp) hn, totientPow, if_neg (by omega), Nat.mul_comm]

lemma totientPow_pos {p : Nat} (hp : 2 ≤ p) (n : Nat) : 1 ≤ totientPow p n := by
  unfold totientPow
  split_ifs with h
  · omega
  · have h1 : 1 ≤ p - 1 := by omega
    have h2 : 1 ≤ p ^ (n - 1) := Nat.pow_pos (by omega)
    exact Nat.mul_pos h1 h2

lemma inv_digit_mul {p : Nat} (hp : IsPrimeNat p) (x : PadicInt p) (hx : IsPadicUnit p x)
    (n : Nat) :
    (x.digit n * (x.digit n ^ (totientPow p n - 1) % p ^ n)) % p ^ n = 1 % p ^ n := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.pow_zero, Nat.mod_one]
  · have hn1 : 1 ≤ n := by omega
    have h1pn : 1 < p ^ n := Nat.one_lt_pow hn (by have := hp.1; omega)
    have hcop := digit_coprime_pow hp.1 x hx hn1
    have htot := totient_pow_eq hp hn1
    have hpos := totientPow_pos hp.1 n
    rw [Nat.mul_mod_mod, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, ← htot]
    rw [Nat.pow_totient_mod_eq_one h1pn hcop, Nat.mod_eq_of_lt h1pn]

def zInv {p : Nat} (hp : IsPrimeNat p) (x : PadicInt p) (hx : IsPadicUnit p x) : PadicInt p where
  digit := fun n => x.digit n ^ (totientPow p n - 1) % p ^ n
  lt_pow := fun n => Nat.mod_lt _ (Nat.pow_pos (by have := hp.1; omega))
  compat := fun n => by
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.pow_zero, Nat.mod_one]
    · have hn1 : 1 ≤ n := by omega
      have hpos : 0 < p ^ n := Nat.pow_pos (by have := hp.1; omega)
      have h1pn : 1 < p ^ n := Nat.one_lt_pow hn (by have := hp.1; omega)
      let yn := x.digit n ^ (totientPow p n - 1) % p ^ n
      let yn1 := x.digit (n + 1) ^ (totientPow p (n + 1) - 1) % p ^ (n + 1)
      change yn1 % p ^ n = yn
      have hyn_lt : yn < p ^ n := Nat.mod_lt _ hpos
      have hmul_n : (x.digit n * yn) % p ^ n = 1 := by
        rw [inv_digit_mul hp x hx n, Nat.mod_eq_of_lt h1pn]
      have hmul_n1 : (x.digit (n + 1) * yn1) % p ^ (n + 1) = 1 := by
        have h1pn1 : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (by have := hp.1; omega)
        rw [inv_digit_mul hp x hx (n + 1), Nat.mod_eq_of_lt h1pn1]
      have hdvd : p ^ n ∣ p ^ (n + 1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_right _ _
      have hmul_n1_mod : (x.digit (n + 1) * yn1) % p ^ n = 1 := by
        rw [← Nat.mod_mod_of_dvd (x.digit (n + 1) * yn1) hdvd, hmul_n1, Nat.mod_eq_of_lt h1pn]
      calc
        yn1 % p ^ n = (yn1 * 1) % p ^ n := by rw [Nat.mul_one]
        _ = (yn1 * ((x.digit n * yn) % p ^ n)) % p ^ n := by rw [hmul_n]
        _ = (yn1 * (x.digit n * yn)) % p ^ n := by rw [Nat.mul_mod_mod]
        _ = ((yn1 * x.digit n) % p ^ n * yn) % p ^ n := by rw [← Nat.mul_assoc, ← Nat.mod_mul_mod]
        _ = (((yn1 % p ^ n * (x.digit n % p ^ n)) % p ^ n) * yn) % p ^ n := by
          rw [Nat.mul_mod yn1 (x.digit n)]
        _ = (((yn1 % p ^ n * (x.digit (n + 1) % p ^ n)) % p ^ n) * yn) % p ^ n := by
          rw [x.compat n, Nat.mod_eq_of_lt (x.lt_pow n)]
        _ = (((yn1 * x.digit (n + 1)) % p ^ n) * yn) % p ^ n := by
          rw [← Nat.mul_mod yn1 (x.digit (n + 1))]
        _ = (((x.digit (n + 1) * yn1) % p ^ n) * yn) % p ^ n := by
          rw [Nat.mul_comm yn1 (x.digit (n + 1))]
        _ = (1 * yn) % p ^ n := by rw [hmul_n1_mod]
        _ = yn := by rw [Nat.one_mul, Nat.mod_eq_of_lt hyn_lt]

lemma part1 (p : Nat) (hp : IsPrimeNat p) (x : PadicInt p) (hx : IsPadicUnit p x) :
    IsWeaklyAdmissibleUnit p x ∧ IsContinuousUnramChar hp.1 x := by
  refine ⟨hx, ?_, ?_, ?_⟩
  · exact zPow_add hp.1 x
  · refine ⟨zInv hp x hx, ?_, ?_⟩
    · apply padicInt_ext
      intro n
      exact inv_digit_mul hp x hx n
    · apply padicInt_ext
      intro n
      simp only [zMul, zInv]
      rw [Nat.mul_comm]
      exact inv_digit_mul hp x hx n
  · intro n hn a b hab
    rw [zPow_digit, zPow_digit]
    have h1pn : 1 < p ^ n := Nat.one_lt_pow (by omega) (by have := hp.1; omega)
    have hcop := digit_coprime_pow hp.1 x hx hn
    have htot := totient_pow_eq hp hn
    rw [Nat.pow_totient_mod h1pn hcop, Nat.pow_totient_mod h1pn hcop (k := b), htot, hab]

lemma part2 (p l : Nat) (hp : IsPrimeNat p) (hl : IsPrimeNat l) (hne : p ≠ l) :
    IsWeaklyAdmissibleUnit p (zOfNat p hp.1 l) ∧
    IsContinuousUnramChar hp.1 (zOfNat p hp.1 l) ∧
    ¬ IsRationalWeilNumber p l := by
  have hunit : IsPadicUnit p (zOfNat p hp.1 l) := by
    simp only [IsPadicUnit, zOfNat, Nat.pow_one]
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    have hcop : Nat.Coprime l p :=
      (Nat.coprime_primes (Nat.prime_def.mpr hl) (Nat.prime_def.mpr hp)).mpr hne.symm
    exact hcop
  have hp1 := part1 p hp (zOfNat p hp.1 l) hunit
  refine ⟨hp1.1, hp1.2, ?_⟩
  rintro ⟨m, hm | hm⟩
  · have hdvd : l ∣ p ^ m := ⟨l, hm.symm⟩
    have hlp : l ∣ p := (Nat.prime_def.mpr hl).dvd_of_dvd_pow hdvd
    rcases hp.2 l hlp with rfl | rfl
    · have := hl.1; omega
    · exact hne rfl
  · have hl2 : 2 ≤ l := hl.1
    have hpm : 1 ≤ p ^ m := Nat.pow_pos (by have := hp.1; omega)
    have h4 : 4 ≤ l * l * p ^ m := by nlinarith
    omega

def evalPolyInt : List Int → Int → Int
  | [], _ => 0
  | c :: rest, x => c + x * evalPolyInt rest x

def sumAbs : List Int → Nat
  | [] => 0
  | c :: rest => c.natAbs + sumAbs rest

lemma fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold fact
    exact Nat.mul_pos (Nat.succ_pos k) ih

lemma le_fact (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold fact
    have h1 : (k + 1) * 1 ≤ (k + 1) * fact k := Nat.mul_le_mul_left (k + 1) (fact_pos k)
    omega

lemma fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [fact]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left (fact m) (Nat.succ_pos m))

lemma liouvillePartial_mod_add (p k r : Nat) :
    liouvillePartial p (k + r) % p ^ fact (k + 1) = liouvillePartial p k % p ^ fact (k + 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, liouvillePartial]
    have hle : fact (k + 1) ≤ fact (k + r + 1) := fact_mono (by omega)
    have hdvd : p ^ fact (k + 1) ∣ p ^ fact (k + r + 1) := Nat.pow_dvd_pow p hle
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left, ih]

lemma liouville_digit_fact {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    (padicLiouville p hp).digit (fact (k + 1)) = liouvillePartial p k % p ^ fact (k + 1) := by
  simp only [padicLiouville]
  have hle : k ≤ fact (k + 1) := Nat.le_trans (Nat.le_succ k) (le_fact (k + 1))
  have hadd : k + (fact (k + 1) - k) = fact (k + 1) := Nat.add_sub_cancel' hle
  have hres := liouvillePartial_mod_add p k (fact (k + 1) - k)
  rw [hadd] at hres
  exact hres

lemma liouvillePartial_le (p : Nat) (hp : 2 ≤ p) (k : Nat) :
    liouvillePartial p k ≤ (k + 1) * p ^ fact k := by
  induction k with
  | zero =>
    simp only [liouvillePartial, fact, Nat.pow_one, Nat.zero_add, Nat.one_mul]
    omega
  | succ k ih =>
    rw [liouvillePartial]
    have hle : p ^ fact k ≤ p ^ fact (k + 1) :=
      Nat.pow_le_pow_right (by omega) (fact_mono (Nat.le_succ k))
    calc liouvillePartial p k + p ^ fact (k + 1)
        ≤ (k + 1) * p ^ fact k + p ^ fact (k + 1) := Nat.add_le_add_right ih _
      _ ≤ (k + 1) * p ^ fact (k + 1) + 1 * p ^ fact (k + 1) := by
          rw [Nat.one_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left (k + 1) hle) _
      _ = (k + 2) * p ^ fact (k + 1) := by rw [← Nat.add_mul]

lemma liouvillePartial_ge (p k : Nat) (hk : 1 ≤ k) : p ^ fact k ≤ liouvillePartial p k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [liouvillePartial]
    exact Nat.le_add_left _ _

lemma evalPolyPadic_digit_eq {p : Nat} (hp : 2 ≤ p) (cs : List Int) (x : PadicInt p)
    (m n : Nat) (hxm : x.digit n = m % p ^ n) :
    (evalPolyPadic hp cs x).digit n =
      (evalPolyInt cs (m : Int) % ((p ^ n : Nat) : Int)).toNat := by
  have hposN : 0 < p ^ n := Nat.pow_pos (by omega)
  have hpos : (0 : Int) < ((p ^ n : Nat) : Int) := by omega
  induction cs with
  | nil =>
    simp only [evalPolyPadic, evalPolyInt, zZero, Int.zero_emod, Int.toNat_zero]
  | cons c rest ih =>
    simp only [evalPolyPadic, evalPolyInt, zAdd, zMul, zOfInt]
    rw [ih, hxm]
    have hc_nn : 0 ≤ c % ((p ^ n : Nat) : Int) :=
      Int.emod_nonneg c (Int.ne_of_gt hpos)
    have hr_nn : 0 ≤ evalPolyInt rest (m : Int) % ((p ^ n : Nat) : Int) :=
      Int.emod_nonneg _ (Int.ne_of_gt hpos)
    have hcast_eq :
        ((((((c % ((p ^ n : Nat) : Int)).toNat +
          ((m % p ^ n) * (evalPolyInt rest (m : Int) % ((p ^ n : Nat) : Int)).toNat) % p ^ n) %
          p ^ n : Nat) : Int)) =
        (c + (m : Int) * evalPolyInt rest (m : Int)) % ((p ^ n : Nat) : Int)) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.natCast_mul]
      rw [Int.toNat_of_nonneg hc_nn, Int.toNat_of_nonneg hr_nn, Int.natCast_emod]
      rw [← Int.mul_emod, ← Int.add_emod]
    have hrhs_nn : 0 ≤ (c + (m : Int) * evalPolyInt rest (m : Int)) % ((p ^ n : Nat) : Int) :=
      Int.emod_nonneg _ (Int.ne_of_gt hpos)
    omega

lemma sumAbs_pos_of_nonZero {cs : List Int} (h : IsNonZeroPoly cs) : 1 ≤ sumAbs cs := by
  rcases h with ⟨c, hmem, hc⟩
  induction cs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumAbs]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
      omega
    · have := ih hrest
      omega

lemma evalPolyInt_eq_zero_of_all_zero {cs : List Int} (h : ¬ IsNonZeroPoly cs) (x : Int) :
    evalPolyInt cs x = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hc : c = 0 := by
      by_contra hne
      exact h ⟨c, List.mem_cons_self, hne⟩
    have hrest : ¬ IsNonZeroPoly rest := by
      rintro ⟨a, ha, hane⟩
      exact h ⟨a, List.mem_cons_of_mem c ha, hane⟩
    simp only [evalPolyInt, hc, ih hrest, mul_zero, add_zero]

lemma evalPolyInt_ne_zero_of_gt {cs : List Int} (hnz : IsNonZeroPoly cs) {x : Nat}
    (hx : sumAbs cs < x) : evalPolyInt cs (x : Int) ≠ 0 := by
  induction cs with
  | nil =>
    rcases hnz with ⟨c, hmem, _⟩
    cases hmem
  | cons c rest ih =>
    by_cases hrest : IsNonZeroPoly rest
    · have hx_rest : sumAbs rest < x := by
        simp only [sumAbs] at hx
        omega
      have hne := ih hrest hx_rest
      have h1 : 1 ≤ (evalPolyInt rest (x : Int)).natAbs := Int.natAbs_pos.mpr hne
      have hc_lt : c.natAbs < x := by
        simp only [sumAbs] at hx
        omega
      simp only [evalPolyInt]
      intro hzero
      have htri := Int.natAbs_add_le (c + (x : Int) * evalPolyInt rest (x : Int)) (-c)
      have hcancel : c + (x : Int) * evalPolyInt rest (x : Int) + -c =
          (x : Int) * evalPolyInt rest (x : Int) := by omega
      rw [hcancel, hzero, Int.natAbs_zero, Nat.zero_add, Int.natAbs_neg,
        Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hle_mul : x ≤ x * (evalPolyInt rest (x : Int)).natAbs :=
        Nat.le_mul_of_pos_right x h1
      omega
    · have hc : c ≠ 0 := by
        rcases hnz with ⟨a, ha, hane⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hane
        · exfalso; exact hrest ⟨a, hmem, hane⟩
      simp only [evalPolyInt, evalPolyInt_eq_zero_of_all_zero hrest, mul_zero, add_zero]
      exact hc

lemma evalPolyInt_natAbs_le (cs : List Int) {x : Nat} (hx : 1 ≤ x) :
    (evalPolyInt cs (x : Int)).natAbs ≤ sumAbs cs * x ^ cs.length := by
  induction cs with
  | nil => simp [evalPolyInt, sumAbs]
  | cons c rest ih =>
    simp only [evalPolyInt, sumAbs, List.length_cons, Nat.pow_succ']
    have htri : (c + (x : Int) * evalPolyInt rest (x : Int)).natAbs ≤
        c.natAbs + x * (evalPolyInt rest (x : Int)).natAbs := by
      have := Int.natAbs_add_le c ((x : Int) * evalPolyInt rest (x : Int))
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this
    have hpow : 1 ≤ x * x ^ rest.length :=
      Nat.mul_pos hx (Nat.pow_pos hx)
    calc (c + (x : Int) * evalPolyInt rest (x : Int)).natAbs
        ≤ c.natAbs + x * (evalPolyInt rest (x : Int)).natAbs := htri
      _ ≤ c.natAbs + x * (sumAbs rest * x ^ rest.length) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left x ih) _
      _ = c.natAbs * 1 + sumAbs rest * (x * x ^ rest.length) := by ring
      _ ≤ c.natAbs * (x * x ^ rest.length) + sumAbs rest * (x * x ^ rest.length) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left c.natAbs hpow) _
      _ = (c.natAbs + sumAbs rest) * (x * x ^ rest.length) := by ring

lemma succ_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    omega

lemma part3 (p : Nat) (hp : IsPrimeNat p) :
    IsWeaklyAdmissibleUnit p (padicLiouville p hp.1) ∧
    IsContinuousUnramChar hp.1 (padicLiouville p hp.1) ∧
    ¬ IsAlgebraicOverQ hp.1 (padicLiouville p hp.1) := by
  have hunit : IsPadicUnit p (padicLiouville p hp.1) := by
    have hfact1 : fact 1 = 1 := rfl
    have hdig : (padicLiouville p hp.1).digit 1 = 1 := by
      simp only [padicLiouville, liouvillePartial, hfact1, Nat.pow_one]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hp.1; omega)]
    simp only [IsPadicUnit, hdig, Nat.gcd_one_left]
  have hp1 := part1 p hp (padicLiouville p hp.1) hunit
  refine ⟨hp1.1, hp1.2, ?_⟩
  rintro ⟨cs, hnz, heval⟩
  set C := sumAbs cs
  set d := cs.length
  set k := C + d + 2
  have hC : 1 ≤ C := sumAbs_pos_of_nonZero hnz
  have hk_ge : 1 ≤ k := by omega
  have hkd_ge : d + 1 ≤ k + 1 := by omega
  set x := liouvillePartial p k
  have hx_ge : p ^ fact k ≤ x := liouvillePartial_ge p k hk_ge
  have hx_le : x ≤ (k + 1) * p ^ fact k := liouvillePartial_le p hp.1 k
  have hx_pos : 1 ≤ x := Nat.le_trans (Nat.pow_pos (by have := hp.1; omega)) hx_ge
  have hpow_lt : C * (k + 1) ^ d < p ^ fact k := by
    have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
    have hk1_le : (k + 1) ^ d ≤ (2 ^ k) ^ d := Nat.pow_le_pow_left (succ_le_two_pow k) d
    rw [← Nat.pow_mul] at hk1_le
    have hprod : C * (k + 1) ^ d < 2 ^ C * 2 ^ (k * d) := by
      have hpos_kd : 0 < (k + 1) ^ d := Nat.pow_pos (by omega)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt hpos_kd)
        (Nat.mul_le_mul_left (2 ^ C) hk1_le)
    rw [← Nat.pow_add] at hprod
    have hexp : C + k * d ≤ fact k := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hfact_ge : k * (C + d + 1) ≤ fact k := by
        conv_rhs => rw [hk_eq, fact]
        rw [← hk_eq]
        exact Nat.mul_le_mul_left k (le_fact (k - 1))
      have hkC : C ≤ k * C := Nat.le_mul_of_pos_left C hk_ge
      nlinarith
    have h2_le_p : 2 ^ (C + k * d) ≤ p ^ fact k :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) (Nat.pow_le_pow_left hp.1 (fact k))
    exact Nat.lt_of_lt_of_le hprod h2_le_p
  have hx_gt_C : C < x := by
    have h1 : 1 ≤ (k + 1) ^ d := Nat.pow_pos (by omega)
    calc C = C * 1 := (Nat.mul_one C).symm
      _ ≤ C * (k + 1) ^ d := Nat.mul_le_mul_left C h1
      _ < p ^ fact k := hpow_lt
      _ ≤ x := hx_ge
  have hval_ne : evalPolyInt cs (x : Int) ≠ 0 := evalPolyInt_ne_zero_of_gt hnz hx_gt_C
  have hval_pos : 1 ≤ (evalPolyInt cs (x : Int)).natAbs := Int.natAbs_pos.mpr hval_ne
  have hdigit0 : (evalPolyPadic hp.1 cs (padicLiouville p hp.1)).digit (fact (k + 1)) = 0 := by
    rw [heval]
    rfl
  rw [evalPolyPadic_digit_eq hp.1 cs (padicLiouville p hp.1) x (fact (k + 1))
    (liouville_digit_fact hp.1 k)] at hdigit0
  have hpos_int : (0 : Int) < ((p ^ fact (k + 1) : Nat) : Int) := by
    have : 0 < p ^ fact (k + 1) := Nat.pow_pos (by have := hp.1; omega)
    omega
  have hmod0 : evalPolyInt cs (x : Int) % ((p ^ fact (k + 1) : Nat) : Int) = 0 := by
    have hnn := Int.emod_nonneg (evalPolyInt cs (x : Int)) (Int.ne_of_gt hpos_int)
    omega
  have hdvd_int : ((p ^ fact (k + 1) : Nat) : Int) ∣ evalPolyInt cs (x : Int) :=
    Int.dvd_of_emod_eq_zero hmod0
  have hdvd_nat : p ^ fact (k + 1) ∣ (evalPolyInt cs (x : Int)).natAbs := by
    rcases hdvd_int with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
  have hle_val : p ^ fact (k + 1) ≤ (evalPolyInt cs (x : Int)).natAbs :=
    Nat.le_of_dvd hval_pos hdvd_nat
  have hval_le : (evalPolyInt cs (x : Int)).natAbs ≤ C * (k + 1) ^ d * p ^ (d * fact k) := by
    calc (evalPolyInt cs (x : Int)).natAbs
        ≤ C * x ^ d := evalPolyInt_natAbs_le cs hx_pos
      _ ≤ C * ((k + 1) * p ^ fact k) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hx_le d)
      _ = C * ((k + 1) ^ d * (p ^ fact k) ^ d) := by rw [Nat.mul_pow]
      _ = C * (k + 1) ^ d * p ^ (d * fact k) := by
          rw [← Nat.pow_mul, Nat.mul_comm (fact k) d, Nat.mul_assoc]
  have hlt_pow : p ^ fact (k + 1) < p ^ ((d + 1) * fact k) := by
    calc p ^ fact (k + 1)
        ≤ C * (k + 1) ^ d * p ^ (d * fact k) := Nat.le_trans hle_val hval_le
      _ < p ^ fact k * p ^ (d * fact k) :=
          Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by have := hp.1; omega))
      _ = p ^ (fact k + d * fact k) := (Nat.pow_add p _ _).symm
      _ = p ^ ((d + 1) * fact k) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hexp_lt : fact (k + 1) < (d + 1) * fact k :=
    (Nat.pow_lt_pow_iff_right (by have := hp.1; omega)).mp hlt_pow
  have hexp_ge : (d + 1) * fact k ≤ fact (k + 1) := by
    rw [fact]
    exact Nat.mul_le_mul_right (fact k) hkd_ge
  omega

end OMA.P_mo_340152

theorem OMA.solution : type_of% @OMA.S_mo_340152.main := by
  exact ⟨OMA.P_mo_340152.part1, OMA.P_mo_340152.part2, OMA.P_mo_340152.part3⟩
