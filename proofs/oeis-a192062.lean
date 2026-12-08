import OMAStatements.S_oeis_a192062
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Real.Sqrt

open OMA.S_oeis_a192062
open Polynomial

namespace OMA.P_oeis_a192062

private noncomputable def oddPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1)

private noncomputable def primorial (k : ℕ) : ℕ :=
  2 * ∏ i ∈ Finset.range k, oddPrime i

private noncomputable def quotient (k n j : ℕ) : ℤ :=
  if k = 0 then companion j n
  else
    let m := primorial k
    let f := Polynomial.cyclotomic m ℤ
    let r := Nat.totient m / 2
    f.coeff r * ((-1 : ℤ) ^ n) ^ r +
      ∑ i ∈ Finset.range r,
        f.coeff i * ((-1 : ℤ) ^ n) ^ i * companion j (2 * (r - i) * n)

private lemma oddPrime_prime (i : ℕ) : Nat.Prime (oddPrime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (i + 1)

private lemma oddPrime_strictMono : StrictMono oddPrime := by
  intro a b hab
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.add_lt_add_right hab 1)

private lemma two_lt_oddPrime (i : ℕ) : 2 < oddPrime i := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  rw [← h0]
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i)

private lemma oddPrime_zero : oddPrime 0 = 3 :=
  Nat.nth_prime_one_eq_three

private lemma primorial_zero : primorial 0 = 2 := by
  simp [primorial]

private lemma primorial_succ (k : ℕ) : primorial (k + 1) = primorial k * oddPrime k := by
  simp [primorial, Finset.prod_range_succ, mul_assoc]

private lemma not_dvd_primorial (k : ℕ) : ¬ oddPrime k ∣ primorial k := by
  intro hd
  have hp := oddPrime_prime k
  rw [primorial, hp.dvd_mul] at hd
  rcases hd with h2 | hprod
  · have hle : oddPrime k ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hgt := two_lt_oddPrime k
    omega
  · rw [Prime.dvd_finset_prod_iff hp.prime] at hprod
    rcases hprod with ⟨i, hi, hid⟩
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hpi := oddPrime_prime i
    have heq : oddPrime k = oddPrime i :=
      (Nat.prime_dvd_prime_iff_eq hp hpi).mp hid
    have hlt := oddPrime_strictMono hi_lt
    omega

private lemma two_lt_primorial {k : ℕ} (hk : 1 ≤ k) : 2 < primorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [primorial_succ]
    rcases k with _ | k
    · rw [primorial_zero, oddPrime_zero]
      omega
    · have h1 := ih (by omega)
      have h2 := two_lt_oddPrime (k + 1)
      nlinarith

private lemma two_mul_half_totient {k : ℕ} (hk : 1 ≤ k) :
    2 * (Nat.totient (primorial k) / 2) = Nat.totient (primorial k) := by
  have heven : Even (Nat.totient (primorial k)) := Nat.totient_even (two_lt_primorial hk)
  rcases heven with ⟨t, ht⟩
  omega

private lemma totient_primorial_succ (k : ℕ) :
    Nat.totient (primorial (k + 1)) + Nat.totient (primorial k) =
      oddPrime k * Nat.totient (primorial k) := by
  have hp := oddPrime_prime k
  have hcop : Nat.Coprime (primorial k) (oddPrime k) :=
    (hp.coprime_iff_not_dvd.mpr (not_dvd_primorial k)).symm
  rw [primorial_succ, Nat.totient_mul hcop, Nat.totient_prime hp]
  have h1 : 1 ≤ oddPrime k := hp.one_le
  zify [h1]
  ring

private lemma reverse_expand {q : ℕ} (hq : 0 < q) (f : ℤ[X]) :
    (Polynomial.expand ℤ q f).reverse = Polynomial.expand ℤ q f.reverse := by
  ext n
  by_cases hn : n ≤ f.natDegree * q
  · rw [Polynomial.coeff_reverse, Polynomial.natDegree_expand, Polynomial.revAt_le hn,
      Polynomial.coeff_expand hq, Polynomial.coeff_expand hq]
    by_cases hq_dvd : q ∣ n
    · rcases hq_dvd with ⟨k, rfl⟩
      have hkq : k ≤ f.natDegree := by
        have : q * k ≤ q * f.natDegree := by simpa [mul_comm] using hn
        exact Nat.le_of_mul_le_mul_left this hq
      have hsub : f.natDegree * q - q * k = q * (f.natDegree - k) := by
        rw [mul_comm f.natDegree q, ← Nat.mul_sub]
      rw [hsub, if_pos ⟨f.natDegree - k, rfl⟩, if_pos ⟨k, rfl⟩,
        Nat.mul_div_cancel_left _ hq, Nat.mul_div_cancel_left _ hq,
        Polynomial.coeff_reverse, Polynomial.revAt_le hkq]
    · have hndvd : ¬ q ∣ (f.natDegree * q - n) := by
        intro hd
        apply hq_dvd
        have hadd : (f.natDegree * q - n) + n = f.natDegree * q := Nat.sub_add_cancel hn
        have hmul : q ∣ (f.natDegree * q - n) + n := hadd.symm ▸ dvd_mul_left q f.natDegree
        exact (Nat.dvd_add_right hd).mp hmul
      rw [if_neg hndvd, if_neg hq_dvd]
  · push_neg at hn
    have h1 : (Polynomial.expand ℤ q f).reverse.natDegree < n := by
      calc (Polynomial.expand ℤ q f).reverse.natDegree
          ≤ (Polynomial.expand ℤ q f).natDegree := Polynomial.reverse_natDegree_le _
        _ = f.natDegree * q := Polynomial.natDegree_expand q f
        _ < n := hn
    have h2 : (Polynomial.expand ℤ q f.reverse).natDegree < n := by
      calc (Polynomial.expand ℤ q f.reverse).natDegree
          = f.reverse.natDegree * q := Polynomial.natDegree_expand q f.reverse
        _ ≤ f.natDegree * q := Nat.mul_le_mul_right q (Polynomial.reverse_natDegree_le f)
        _ < n := hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]

private lemma reverse_cyclotomic_primorial (k : ℕ) :
    (Polynomial.cyclotomic (primorial k) ℤ).reverse = Polynomial.cyclotomic (primorial k) ℤ := by
  induction k with
  | zero =>
    rw [primorial_zero, Polynomial.cyclotomic_two]
    ext n
    have hdeg : (X + 1 : ℤ[X]).natDegree = 1 := by
      compute_degree!
    rw [Polynomial.coeff_reverse, hdeg]
    rcases n with _ | _ | n
    · rw [Polynomial.revAt_le (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [Polynomial.revAt_le (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · have hrev_gt : Polynomial.revAt 1 (n + 2) = n + 2 := by
        change (if n + 2 ≤ 1 then 1 - (n + 2) else n + 2) = n + 2
        exact if_neg (by omega)
      rw [hrev_gt]
  | succ k ih =>
    have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul
      (oddPrime_prime k) (not_dvd_primorial k) ℤ
    rw [← primorial_succ] at hexp
    have hrev := congrArg Polynomial.reverse hexp
    rw [reverse_expand (oddPrime_prime k).pos, ih, hexp,
      Polynomial.reverse_mul_of_domain, ih] at hrev
    exact mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero (primorial k) ℤ) hrev.symm

private noncomputable def evalHom (f : ℤ[X]) (d : ℕ) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℝ) * a ^ i * b ^ (d - i)

private lemma evalHom_eq_mul_eval {f : ℤ[X]} {d : ℕ} (hd : f.natDegree ≤ d)
    {a b : ℝ} (hb : b ≠ 0) :
    evalHom f d a b = b ^ d * (f.map (Int.castRingHom ℝ)).eval (a / b) := by
  have hdeg : (f.map (Int.castRingHom ℝ)).natDegree < d + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hd)
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  unfold evalHom
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, eq_intCast, div_pow]
  have hbd : b ^ d = b ^ (d - i) * b ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hid]
  have hbi : b ^ i ≠ 0 := pow_ne_zero i hb
  rw [hbd]
  field_simp [hbi]

private lemma evalHom_mul {f g : ℤ[X]} {d₁ d₂ : ℕ}
    (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂) {a b : ℝ} (hb : b ≠ 0) :
    evalHom (f * g) (d₁ + d₂) a b = evalHom f d₁ a b * evalHom g d₂ a b := by
  have hfg : (f * g).natDegree ≤ d₁ + d₂ :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg)
  rw [evalHom_eq_mul_eval hfg hb, evalHom_eq_mul_eval hf hb, evalHom_eq_mul_eval hg hb,
    Polynomial.map_mul, Polynomial.eval_mul, pow_add]
  ring

private lemma evalHom_expand {f : ℤ[X]} {d q : ℕ}
    (hf : f.natDegree ≤ d) {a b : ℝ} (hb : b ≠ 0) :
    evalHom (Polynomial.expand ℤ q f) (q * d) a b = evalHom f d (a ^ q) (b ^ q) := by
  have hexp : (Polynomial.expand ℤ q f).natDegree ≤ q * d := by
    rw [Polynomial.natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left q hf
  have hbq : b ^ q ≠ 0 := pow_ne_zero q hb
  rw [evalHom_eq_mul_eval hexp hb, evalHom_eq_mul_eval hf hbq,
    Polynomial.map_expand, Polynomial.expand_eval, div_pow, pow_mul]

private lemma evalHom_palindromic {f : ℤ[X]} {r : ℕ}
    (hdeg : f.natDegree = 2 * r) (hrev : f.reverse = f) (a b : ℝ) :
    evalHom f (2 * r) a b =
      (f.coeff r : ℝ) * (a * b) ^ r +
        ∑ i ∈ Finset.range r,
          (f.coeff i : ℝ) * (a * b) ^ i * (a ^ (2 * (r - i)) + b ^ (2 * (r - i))) := by
  unfold evalHom
  rw [show 2 * r + 1 = (r + 1) + r by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hsym : ∀ i ≤ 2 * r, f.coeff (2 * r - i) = f.coeff i := by
    intro i hi
    have h1 := congrArg (fun p => p.coeff i) hrev
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hi] at h1
    exact h1
  have hmid : (f.coeff r : ℝ) * a ^ r * b ^ (2 * r - r) = (f.coeff r : ℝ) * (a * b) ^ r := by
    rw [show 2 * r - r = r by omega, mul_pow]
    ring
  have htail :
      ∑ x ∈ Finset.range r, (f.coeff (r + 1 + x) : ℝ) * a ^ (r + 1 + x) * b ^ (2 * r - (r + 1 + x)) =
        ∑ i ∈ Finset.range r, (f.coeff i : ℝ) * a ^ (2 * r - i) * b ^ i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    have hidx1 : r + 1 + (r - 1 - i) = 2 * r - i := by omega
    have hidx2 : 2 * r - (2 * r - i) = i := by omega
    rw [hidx1, hidx2, hsym i (by omega)]
  rw [hmid, htail]
  have hcombine :
      (∑ i ∈ Finset.range r, (f.coeff i : ℝ) * a ^ i * b ^ (2 * r - i)) +
          (f.coeff r : ℝ) * (a * b) ^ r +
          (∑ i ∈ Finset.range r, (f.coeff i : ℝ) * a ^ (2 * r - i) * b ^ i) =
        (f.coeff r : ℝ) * (a * b) ^ r +
          ∑ i ∈ Finset.range r,
            ((f.coeff i : ℝ) * a ^ i * b ^ (2 * r - i) +
              (f.coeff i : ℝ) * a ^ (2 * r - i) * b ^ i) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hcombine]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i < r := Finset.mem_range.mp hi
  have hexp : 2 * r - i = i + 2 * (r - i) := by omega
  rw [hexp, pow_add, pow_add, mul_pow]
  ring

private lemma denom_zero_even (m : ℕ) : denominator 0 (2 * m) = m := by
  induction m with
  | zero => simp [denominator]
  | succ m ih =>
    have hodd : ∀ t : ℕ, denominator 0 (2 * t + 1) = 1 := by
      intro t
      induction t with
      | zero => simp [denominator]
      | succ t iht =>
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, denominator]
        simp [iht]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, denominator]
    simp [ih, hodd m]

private lemma denom_zero_odd (m : ℕ) : denominator 0 (2 * m + 1) = 1 := by
  induction m with
  | zero => simp [denominator]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, denominator]
    simp [ih]

private lemma comp_zero_even (m : ℕ) : companion 0 (2 * m) = 2 := by
  induction m with
  | zero => simp [companion]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, companion]
    simp [ih]

private lemma comp_zero_odd (m : ℕ) : companion 0 (2 * m + 1) = 2 * m + 1 := by
  induction m with
  | zero => simp [companion]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, companion]
    simp only [ih, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte, one_mul]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, comp_zero_even]
    omega

private noncomputable def rx (j : ℕ) : ℝ := Real.sqrt (j : ℝ)
private noncomputable def rd (j : ℕ) : ℝ := Real.sqrt ((j : ℝ) + 4)
private noncomputable def rα (j : ℕ) : ℝ := (rx j + rd j) / 2
private noncomputable def rβ (j : ℕ) : ℝ := (rx j - rd j) / 2

private lemma rx_sq (j : ℕ) : (rx j) ^ 2 = (j : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg j)

private lemma rd_sq (j : ℕ) : (rd j) ^ 2 = (j : ℝ) + 4 :=
  Real.sq_sqrt (by positivity)

private lemma rd_ne_zero (j : ℕ) : rd j ≠ 0 := by
  intro h
  have hsq := rd_sq j
  rw [h] at hsq
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

private lemma rα_add_rβ (j : ℕ) : rα j + rβ j = rx j := by
  unfold rα rβ
  ring

private lemma rα_sub_rβ (j : ℕ) : rα j - rβ j = rd j := by
  unfold rα rβ
  ring

private lemma rα_mul_rβ (j : ℕ) : rα j * rβ j = -1 := by
  unfold rα rβ
  have hx := rx_sq j
  have hd := rd_sq j
  nlinarith

private lemma rβ_ne_zero (j : ℕ) : rβ j ≠ 0 := by
  intro h
  have hmul := rα_mul_rβ j
  rw [h, mul_zero] at hmul
  norm_num at hmul

private lemma rα_sq (j : ℕ) : (rα j) ^ 2 = rx j * rα j + 1 := by
  calc (rα j) ^ 2 = rα j * (rα j + rβ j) - rα j * rβ j := by ring
    _ = rx j * rα j + 1 := by rw [rα_add_rβ, rα_mul_rβ]; ring

private lemma rβ_sq (j : ℕ) : (rβ j) ^ 2 = rx j * rβ j + 1 := by
  calc (rβ j) ^ 2 = rβ j * (rα j + rβ j) - rα j * rβ j := by ring
    _ = rx j * rβ j + 1 := by rw [rα_add_rβ, rα_mul_rβ]; ring

private lemma companion_binet (j : ℕ) :
    ∀ n : ℕ,
      (if n % 2 = 0 then (companion j n : ℝ) else rx j * (companion j n : ℝ)) =
        (rα j) ^ n + (rβ j) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [companion]
      norm_num
    · simp [companion, rα_add_rβ]
    · have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hα := rα_sq j
      have hβ := rβ_sq j
      have hx := rx_sq j
      rw [companion]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        have hn2 : (n + 2) % 2 = 0 := by omega
        simp only [hn, hn1, hn2, ↓reduceIte] at ih0 ih1 ⊢
        push_cast
        have hstep :
            (companion j n : ℝ) + (j : ℝ) * (companion j (n + 1) : ℝ) =
              (companion j n : ℝ) + rx j * (rx j * (companion j (n + 1) : ℝ)) := by
          rw [← mul_assoc, ← sq, hx]
        rw [hstep, ih0, ih1]
        have hpow :
            (rα j) ^ (n + 2) + (rβ j) ^ (n + 2) =
              (rα j) ^ n * (rα j) ^ 2 + (rβ j) ^ n * (rβ j) ^ 2 := by
          rw [pow_add, pow_add]
        rw [hpow, hα, hβ]
        ring
      · have hn1 : (n + 1) % 2 = 0 := by omega
        have hn2 : (n + 2) % 2 ≠ 0 := by omega
        simp only [hn, hn1, hn2, ↓reduceIte] at ih0 ih1 ⊢
        push_cast
        have hstep :
            rx j * ((companion j n : ℝ) + 1 * (companion j (n + 1) : ℝ)) =
              rx j * (companion j n : ℝ) + rx j * (companion j (n + 1) : ℝ) := by
          ring
        rw [hstep, ih0, ih1]
        have hpow :
            (rα j) ^ (n + 2) + (rβ j) ^ (n + 2) =
              (rα j) ^ n * (rα j) ^ 2 + (rβ j) ^ n * (rβ j) ^ 2 := by
          rw [pow_add, pow_add]
        rw [hpow, hα, hβ]
        ring

private lemma companion_even_binet (j m : ℕ) :
    (companion j (2 * m) : ℝ) = (rα j) ^ (2 * m) + (rβ j) ^ (2 * m) := by
  have h := companion_binet j (2 * m)
  simpa using h

private lemma denominator_binet (j : ℕ) :
    ∀ n : ℕ,
      (if n % 2 = 0 then rx j * rd j * (denominator j n : ℝ) else rd j * (denominator j n : ℝ)) =
        (rα j) ^ n - (rβ j) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [denominator]
    · simp [denominator, rα_sub_rβ]
    · have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hα := rα_sq j
      have hβ := rβ_sq j
      have hx := rx_sq j
      rw [denominator]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        have hn2 : (n + 2) % 2 = 0 := by omega
        simp only [hn, hn1, hn2, ↓reduceIte] at ih0 ih1 ⊢
        push_cast
        have hstep :
            rx j * rd j * ((denominator j n : ℝ) + 1 * (denominator j (n + 1) : ℝ)) =
              rx j * rd j * (denominator j n : ℝ) + rx j * (rd j * (denominator j (n + 1) : ℝ)) := by
          ring
        rw [hstep, ih0, ih1]
        have hpow :
            (rα j) ^ (n + 2) - (rβ j) ^ (n + 2) =
              (rα j) ^ n * (rα j) ^ 2 - (rβ j) ^ n * (rβ j) ^ 2 := by
          rw [pow_add, pow_add]
        rw [hpow, hα, hβ]
        ring
      · have hn1 : (n + 1) % 2 = 0 := by omega
        have hn2 : (n + 2) % 2 ≠ 0 := by omega
        simp only [hn, hn1, hn2, ↓reduceIte] at ih0 ih1 ⊢
        push_cast
        have hstep :
            rd j * ((denominator j n : ℝ) + (j : ℝ) * (denominator j (n + 1) : ℝ)) =
              rd j * (denominator j n : ℝ) + rx j * (rx j * rd j * (denominator j (n + 1) : ℝ)) := by
          have : rx j * (rx j * rd j * (denominator j (n + 1) : ℝ)) =
              (rx j) ^ 2 * rd j * (denominator j (n + 1) : ℝ) := by ring
          rw [this, hx]
          ring
        rw [hstep, ih0, ih1]
        have hpow :
            (rα j) ^ (n + 2) - (rβ j) ^ (n + 2) =
              (rα j) ^ n * (rα j) ^ 2 - (rβ j) ^ n * (rβ j) ^ 2 := by
          rw [pow_add, pow_add]
        rw [hpow, hα, hβ]
        ring

private lemma part1 (n j : ℕ) :
    denominator j (2 * n) = companion j n * denominator j n := by
  by_cases hj : j = 0
  · subst hj
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * (2 * m) = 2 * (2 * m) by rfl, denom_zero_even, denom_zero_even, comp_zero_even]
      push_cast
      ring
    · rw [denom_zero_even, comp_zero_odd, denom_zero_odd]
      push_cast
      ring
  · have hxj : rx j ≠ 0 := by
      intro h
      have hsq := rx_sq j
      rw [h] at hsq
      have : (j : ℝ) = 0 := by linarith
      exact hj (Nat.cast_eq_zero.mp this)
    have hxd : rx j * rd j ≠ 0 := mul_ne_zero hxj (rd_ne_zero j)
    apply Int.cast_injective (α := ℝ)
    apply mul_left_cancel₀ hxd
    push_cast
    have h2n := denominator_binet j (2 * n)
    simp only [Nat.mul_mod_right, ↓reduceIte] at h2n
    rw [h2n]
    have hcn := companion_binet j n
    have hdn := denominator_binet j n
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte] at hcn hdn
      have hrhs :
          rx j * rd j * ((companion j n : ℝ) * (denominator j n : ℝ)) =
            (companion j n : ℝ) * (rx j * rd j * (denominator j n : ℝ)) := by ring
      rw [hrhs, hcn, hdn, pow_mul, pow_mul]
      ring
    · simp only [hn, ↓reduceIte] at hcn hdn
      have hrhs :
          rx j * rd j * ((companion j n : ℝ) * (denominator j n : ℝ)) =
            (rx j * (companion j n : ℝ)) * (rd j * (denominator j n : ℝ)) := by ring
      rw [hrhs, hcn, hdn, pow_mul, pow_mul]
      ring

private lemma quotient_pos_eq_evalHom {k : ℕ} (hk : 1 ≤ k) (n j : ℕ) :
    (quotient k n j : ℝ) =
      evalHom (Polynomial.cyclotomic (primorial k) ℤ) (Nat.totient (primorial k))
        ((rα j) ^ n) ((rβ j) ^ n) := by
  have hk0 : k ≠ 0 := by omega
  have h2r : 2 * (Nat.totient (primorial k) / 2) = Nat.totient (primorial k) :=
    two_mul_half_totient hk
  have hdeg : (Polynomial.cyclotomic (primorial k) ℤ).natDegree =
      2 * (Nat.totient (primorial k) / 2) := by
    rw [Polynomial.natDegree_cyclotomic, h2r]
  have hrev := reverse_cyclotomic_primorial k
  rw [← h2r, evalHom_palindromic hdeg hrev]
  unfold quotient
  rw [if_neg hk0]
  push_cast
  have hab : (rα j) ^ n * (rβ j) ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, rα_mul_rβ]
  rw [hab]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpow : ((rα j) ^ n) ^ (2 * (Nat.totient (primorial k) / 2 - i)) +
      ((rβ j) ^ n) ^ (2 * (Nat.totient (primorial k) / 2 - i)) =
      (companion j (2 * (Nat.totient (primorial k) / 2 - i) * n) : ℝ) := by
    rw [← pow_mul, ← pow_mul, mul_comm n,
      show 2 * (Nat.totient (primorial k) / 2 - i) * n =
        2 * ((Nat.totient (primorial k) / 2 - i) * n) by ring,
      companion_even_binet]
  rw [hpow]

private lemma quotient_one_formula (n j : ℕ) :
    quotient 1 n j = companion j (2 * n) - (-1 : ℤ) ^ n := by
  unfold quotient
  have hprim : primorial 1 = 6 := by
    rw [primorial_succ, primorial_zero, oddPrime_zero]
  have htot : Nat.totient 6 = 2 := by decide
  simp only [Nat.one_ne_zero, ↓reduceIte, hprim, htot]
  rw [Polynomial.cyclotomic_six]
  simp [Finset.sum_range_one, Polynomial.coeff_one]
  ring

private lemma part2_zero (n j : ℕ) :
    quotient 0 (Nat.nth Nat.Prime 1 * n) j = quotient 0 n j * quotient 1 n j := by
  rw [Nat.nth_prime_one_eq_three]
  change companion j (3 * n) = companion j n * quotient 1 n j
  rw [quotient_one_formula]
  by_cases hj : j = 0
  · subst hj
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 3 * (2 * m) = 2 * (3 * m) by ring, comp_zero_even, comp_zero_even,
        show 2 * (2 * m) = 2 * (2 * m) by rfl, comp_zero_even]
      have hneg : (-1 : ℤ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [hneg]
      ring
    · rw [show 3 * (2 * m + 1) = 2 * (3 * m + 1) + 1 by ring, comp_zero_odd, comp_zero_odd,
        comp_zero_even]
      have hneg : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
      rw [hneg]
      push_cast
      ring
  · have hxj : rx j ≠ 0 := by
      intro h
      have hsq := rx_sq j
      rw [h] at hsq
      have : (j : ℝ) = 0 := by linarith
      exact hj (Nat.cast_eq_zero.mp this)
    apply Int.cast_injective (α := ℝ)
    push_cast
    have h2n := companion_even_binet j n
    have hneg : (-1 : ℝ) ^ n = (rα j) ^ n * (rβ j) ^ n := by
      rw [← mul_pow, rα_mul_rβ]
    have hcn := companion_binet j n
    have hc3n := companion_binet j (3 * n)
    by_cases hn : n % 2 = 0
    · have h3n : (3 * n) % 2 = 0 := by omega
      simp only [hn, h3n, ↓reduceIte] at hcn hc3n
      rw [hc3n, hcn, h2n, hneg, show 3 * n = n * 3 by ring,
        show 2 * n = n * 2 by ring, pow_mul, pow_mul, pow_mul, pow_mul]
      ring
    · have h3n : (3 * n) % 2 ≠ 0 := by omega
      simp only [hn, h3n, ↓reduceIte] at hcn hc3n
      apply mul_left_cancel₀ hxj
      have hrhs :
          rx j * ((companion j n : ℝ) * ((companion j (2 * n) : ℝ) - (-1 : ℝ) ^ n)) =
            (rx j * (companion j n : ℝ)) * ((companion j (2 * n) : ℝ) - (-1 : ℝ) ^ n) := by
        ring
      rw [hc3n, hrhs, hcn, h2n, hneg, show 3 * n = n * 3 by ring,
        show 2 * n = n * 2 by ring, pow_mul, pow_mul, pow_mul, pow_mul]
      ring

private lemma part2_succ (k n j : ℕ) :
    quotient (k + 1) (Nat.nth Nat.Prime (k + 2) * n) j =
      quotient (k + 1) n j * quotient (k + 2) n j := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hk2 : 1 ≤ k + 2 := Nat.succ_le_succ (Nat.zero_le (k + 1))
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [quotient_pos_eq_evalHom hk1, quotient_pos_eq_evalHom hk1, quotient_pos_eq_evalHom hk2]
  change evalHom (Polynomial.cyclotomic (primorial (k + 1)) ℤ) (Nat.totient (primorial (k + 1)))
      ((rα j) ^ (oddPrime (k + 1) * n)) ((rβ j) ^ (oddPrime (k + 1) * n)) =
    evalHom (Polynomial.cyclotomic (primorial (k + 1)) ℤ) (Nat.totient (primorial (k + 1)))
      ((rα j) ^ n) ((rβ j) ^ n) *
    evalHom (Polynomial.cyclotomic (primorial (k + 2)) ℤ) (Nat.totient (primorial (k + 2)))
      ((rα j) ^ n) ((rβ j) ^ n)
  have hbn : (rβ j) ^ n ≠ 0 := pow_ne_zero n (rβ_ne_zero j)
  have hdeg1 : (Polynomial.cyclotomic (primorial (k + 1)) ℤ).natDegree ≤
      Nat.totient (primorial (k + 1)) := by
    rw [Polynomial.natDegree_cyclotomic]
  have hdeg2 : (Polynomial.cyclotomic (primorial (k + 2)) ℤ).natDegree ≤
      Nat.totient (primorial (k + 2)) := by
    rw [Polynomial.natDegree_cyclotomic]
  rw [show oddPrime (k + 1) * n = n * oddPrime (k + 1) by ring,
    pow_mul, pow_mul, ← evalHom_expand hdeg1 hbn]
  have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul
    (oddPrime_prime (k + 1)) (not_dvd_primorial (k + 1)) ℤ
  rw [← primorial_succ] at hexp
  rw [hexp, ← totient_primorial_succ (k + 1), evalHom_mul hdeg2 hdeg1 hbn, mul_comm]

end OMA.P_oeis_a192062

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := by
  refine ⟨OMA.P_oeis_a192062.part1, OMA.P_oeis_a192062.quotient, ?_, ?_⟩
  · intro n j
    simp [OMA.P_oeis_a192062.quotient]
  · intro k n j
    rcases k with _ | k
    · exact OMA.P_oeis_a192062.part2_zero n j
    · exact OMA.P_oeis_a192062.part2_succ k n j
