import OMAStatements.S_mo_343558
import Mathlib

open OMA.S_mo_343558 Finset
open scoped BigOperators

namespace OMA.P_mo_343558

def binomGcd : Nat → Nat := fun m =>
  Nat.rec 0 (fun k acc => Nat.gcd (Nat.choose m (k + 1)) acc) (m - 1)
def gamma : Nat → Nat := fun n => binomGcd (n + 1)
def C : Nat → Nat → Int := fun n i => Int.ofNat (Nat.choose (n + 1) i / gamma n)
def isSymCocycle : Nat → (Nat → Int) → Prop := fun n c =>
  (∀ i, 1 ≤ i → i ≤ n → c i = c (n + 1 - i)) ∧
  (∀ i j k, 1 ≤ i → 1 ≤ j → 1 ≤ k → i + j + k = n + 1 →
    Int.ofNat (Nat.choose (i + j) i) * c (i + j) =
    Int.ofNat (Nat.choose (j + k) j) * c i)
def zeroR : Int × (Nat → Int) := (0, fun _ => 0)
def oneR : Int × (Nat → Int) := (1, fun _ => 0)
def addR : (Int × (Nat → Int)) → (Int × (Nat → Int)) → (Int × (Nat → Int)) :=
  fun u v => (u.1 + v.1, fun k => u.2 k + v.2 k)
def mulR : (Int × (Nat → Int)) → (Int × (Nat → Int)) → (Int × (Nat → Int)) :=
  fun u v => (u.1 * v.1, fun k => u.1 * v.2 k + v.1 * u.2 k)
def sumR : Nat → (Nat → Int × (Nat → Int)) → Int × (Nat → Int) := fun n f =>
  Nat.rec zeroR (fun k acc => addR acc (f k)) n
def basisB : Nat → Int × (Nat → Int) := fun n =>
  (0, fun k => if k = n then 1 else 0)
def negBasisB : Nat → Int × (Nat → Int) := fun n =>
  (0, fun k => if k = n then -1 else 0)
def onePS2 : Nat → Nat → Int × (Nat → Int) := fun i j =>
  if i = 0 ∧ j = 0 then oneR else zeroR
def mulPS2 : (Nat → Nat → Int × (Nat → Int)) → (Nat → Nat → Int × (Nat → Int)) →
    Nat → Nat → Int × (Nat → Int) := fun P Q i j =>
  sumR (i + 1) (fun p => sumR (j + 1) (fun q => mulR (P p q) (Q (i - p) (j - q))))
def powPS2 : (Nat → Nat → Int × (Nat → Int)) → Nat →
    Nat → Nat → Int × (Nat → Int) := fun P m =>
  Nat.rec onePS2 (fun _ acc => mulPS2 acc P) m
def compPS2 : (Nat → Int × (Nat → Int)) → (Nat → Nat → Int × (Nat → Int)) →
    Nat → Nat → Int × (Nat → Int) := fun s P i j =>
  sumR (i + j) (fun k => mulR (s (k + 1)) (powPS2 P (k + 1) i j))
def expCoeff : Nat → Int × (Nat → Int) := fun m =>
  if m = 0 then zeroR else if m = 1 then oneR else basisB (m - 1)
def logCoeff : Nat → Int × (Nat → Int) := fun m =>
  if m = 0 then zeroR else if m = 1 then oneR else negBasisB (m - 1)
def logX : Nat → Nat → Int × (Nat → Int) := fun i j =>
  if j = 0 then logCoeff i else zeroR
def expX : Nat → Nat → Int × (Nat → Int) := fun i j =>
  if j = 0 then expCoeff i else zeroR
def logXplusLogY : Nat → Nat → Int × (Nat → Int) := fun i j =>
  addR (if j = 0 then logCoeff i else zeroR) (if i = 0 then logCoeff j else zeroR)
def hFGL : Nat → Nat → Int × (Nat → Int) := compPS2 expCoeff logXplusLogY
def hurewiczIndec : Nat → Int → Int := fun n r => r * Int.ofNat (gamma n)

def B (n i : Nat) := Nat.choose (n + 1) i
def foldGcd (n m : Nat) : Nat := Nat.rec 0 (fun k acc => Nat.gcd (B n (k + 1)) acc) m

lemma gdvd (n m d : Nat) : d ∣ foldGcd n m ↔ ∀ i, 1 ≤ i → i ≤ m → d ∣ B n i := by
  induction m with
  | zero => simp [foldGcd]; omega
  | succ m ih =>
    change d ∣ Nat.gcd (B n (m + 1)) (foldGcd n m) ↔ _
    rw [Nat.dvd_gcd_iff, ih]
    constructor
    · rintro ⟨a, b⟩ i hi him
      by_cases h : i = m + 1
      · simpa [h] using a
      · exact b i hi (by omega)
    · intro h
      exact ⟨h _ (by omega) (by omega), fun i hi him => h i hi (by omega)⟩

lemma gamma_eq (n : Nat) : gamma n = (Icc 1 n).gcd (B n) := by
  have h : gamma n = foldGcd n n := by simp [gamma, binomGcd, foldGcd, B]
  rw [h]
  apply Nat.dvd_antisymm <;> simp only [gdvd, Finset.dvd_gcd_iff, Finset.mem_Icc]
  · intro i hi
    exact (gdvd n n _).mp dvd_rfl i hi.1 hi.2
  · intro i hi him
    exact Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hi, him⟩)

lemma gpos (n : Nat) (hn : 1 ≤ n) : 0 < gamma n := by
  rw [gamma_eq]
  apply Nat.pos_of_ne_zero
  refine Finset.gcd_ne_zero_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
  simp [B]

lemma coeff (n i : Nat) (hi : 1 ≤ i) (hin : i ≤ n) :
    (gamma n : Int) * C n i = (B n i : Int) := by
  have h : gamma n ∣ B n i := by
    rw [gamma_eq]
    exact Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hi, hin⟩)
  change (gamma n : Int) * (↑(B n i / gamma n) : Int) = (B n i : Int)
  exact_mod_cast Nat.mul_div_cancel' h

lemma prime_gamma {p t : Nat} (hp : p.Prime) (ht : 1 ≤ t) : gamma (p ^ t - 1) = p := by
  have he : p ^ t - 1 + 1 = p ^ t := by have := pow_pos hp.pos t; omega
  rw [gamma_eq]
  change (Icc 1 (p ^ t - 1)).gcd (Nat.choose (p ^ t - 1 + 1)) = p
  rw [he, Choose.gcd_choose_eq_minFac_of_isPrimePow, hp.pow_minFac (by omega)]
  exact (isPrimePow_nat_iff _).mpr ⟨p, t, hp, by omega, rfl⟩

lemma other_gamma {n : Nat} (hn : 1 ≤ n)
    (h : ¬ ∃ p t, Nat.Prime p ∧ 1 ≤ t ∧ n + 1 = p ^ t) : gamma n = 1 := by
  rw [gamma_eq]
  change (Icc 1 n).gcd (Nat.choose (n + 1)) = 1
  have h' : ¬ IsPrimePow (n + 1) := by
    intro hh
    obtain ⟨p,t,hp,ht,he⟩ := (isPrimePow_nat_iff _).mp hh
    exact h ⟨p,t,hp,by omega,he.symm⟩
  simpa using Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega : 1 < n + 1) h'

lemma square_ndvd {p t : Nat} (hp : p.Prime) (ht : 1 ≤ t) :
    ¬ p ^ 2 ∣ (p ^ t).choose (p ^ (t - 1)) := by
  apply emultiplicity_lt_iff_not_dvd.mp
  rw [hp.emultiplicity_choose_prime_pow (Nat.pow_le_pow_right hp.pos (by omega)) (pow_ne_zero _ hp.ne_zero),
    multiplicity_pow_self_of_prime (Nat.prime_iff.mp hp)]
  have he : t - (t - 1) = 1 := by omega
  simp [he]

lemma cocycle (n : Nat) (hn : 1 ≤ n) : isSymCocycle n (C n) := by
  constructor
  · intro i hi hin
    simp only [C, Nat.choose_symm (by omega : i ≤ n + 1)]
  · intro i j k hi hj hk h
    have e := Nat.choose_mul (n := n + 1) (k := i + j) (s := i) (by omega)
    rw [show n + 1 - i = j + k by omega, show i + j - i = j by omega] at e
    have e' : (B n (i+j) : Int) * ((i+j).choose i : Int) =
        (B n i : Int) * ((j+k).choose j : Int) := by exact_mod_cast e
    rw [← coeff n (i+j) (by omega) (by omega), ← coeff n i hi (by omega)] at e'
    change ((i+j).choose i : Int) * C n (i+j) = ((j+k).choose j : Int) * C n i
    have hg : (gamma n : Int) ≠ 0 := by exact_mod_cast (gpos n hn).ne'
    apply mul_left_cancel₀ hg
    linear_combination e'

lemma ratio (n : Nat) {c : Nat → Int} (hc : isSymCocycle n c) (i : Nat)
    (hi : 1 ≤ i) (hin : i ≤ n) : (B n 1 : Int) * c i = (B n i : Int) * c 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 0
    · simp [h]
    have hc' := hc.2 i 1 (n - i) (by omega) le_rfl (by omega) (by omega)
    change ((i+1).choose i : Int) * c (i+1) = ((1+(n-i)).choose 1 : Int) * c i at hc'
    simp only [Nat.choose_succ_self_right, Nat.choose_one_right, show 1 + (n-i) = n+1-i by omega] at hc'
    have hb := Nat.choose_mul (n := n+1) (k := i+1) (s := i) (by omega)
    rw [show i+1-i = 1 by omega, Nat.choose_one_right,
      Nat.choose_succ_self_right] at hb
    have hb' : (B n (i+1) : Int) * (i+1 : Nat) = (B n i : Int) * (n+1-i : Nat) := by
      exact_mod_cast hb
    have e := ih (by omega) (by omega)
    apply mul_left_cancel₀ (show (i : Int) + 1 ≠ 0 by omega)
    push_cast only [Nat.cast_add, Nat.cast_one] at hc' hb' ⊢
    linear_combination (B n 1 : Int) * hc' - c 1 * hb' + ((n + 1 - i : Nat) : Int) * e

lemma bezout_dvd (n m : Nat) (a b : Int) (h : ∀ i, 1 ≤ i → i ≤ m → b ∣ a * (B n i : Int)) :
    b ∣ a * (foldGcd n m : Int) := by
  induction m with
  | zero => simp [foldGcd]
  | succ m ih =>
    change b ∣ a * ((Nat.gcd (B n (m+1)) (foldGcd n m) : Nat) : Int)
    rw [Nat.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add
      ((h _ (by omega) (by omega)).trans (dvd_mul_right _ _))
      ((ih fun i hi him => h i hi (by omega)).trans (dvd_mul_right _ _))

lemma cocycle_basis (n : Nat) (hn : 1 ≤ n) (c : Nat → Int) (hc : isSymCocycle n c) :
    ∃ r : Int, (∀ i, 1 ≤ i → i ≤ n → c i = r * C n i) ∧
      ∀ r' : Int, (∀ i, 1 ≤ i → i ≤ n → c i = r' * C n i) → r' = r := by
  obtain ⟨r, hr⟩ := bezout_dvd n n (c 1) (B n 1) (fun i hi hin =>
    ⟨c i, by rw [ratio n hc i hi hin, mul_comm]⟩)
  change c 1 * (gamma n : Int) = (B n 1 : Int) * r at hr
  have hB : (B n 1 : Int) ≠ 0 := by simp [B]; omega
  have hC : C n 1 ≠ 0 := by intro h; apply hB; rw [← coeff n 1 le_rfl hn, h, mul_zero]
  have hg : (gamma n : Int) ≠ 0 := by exact_mod_cast (gpos n hn).ne'
  have hr' : ∀ i, 1 ≤ i → i ≤ n → c i = r * C n i := by
    intro i hi hin
    have e := ratio n hc i hi hin
    apply mul_left_cancel₀ (mul_ne_zero hB hg)
    linear_combination (gamma n : Int) * e + (B n i : Int) * hr
      - (B n 1 : Int) * r * (coeff n i hi hin)
  exact ⟨r, hr', fun r' h => mul_right_cancel₀ hC ((h 1 le_rfl hn).symm.trans (hr' 1 le_rfl hn))⟩

@[simp] lemma sum_fst (m : Nat) (f : Nat → Int × (Nat → Int)) :
    (sumR m f).1 = ∑ a ∈ range m, (f a).1 := by
  induction m with
  | zero => simp [sumR, zeroR]
  | succ m ih =>
    rw [sum_range_succ]
    exact congrArg (· + (f m).1) ih

@[simp] lemma sum_snd (m : Nat) (f : Nat → Int × (Nat → Int)) (k : Nat) :
    (sumR m f).2 k = ∑ a ∈ range m, (f a).2 k := by
  induction m with
  | zero => simp [sumR, zeroR]
  | succ m ih =>
    rw [sum_range_succ]
    exact congrArg (· + (f m).2 k) ih

lemma pow_one_coeff (P : Nat → Nat → Int × (Nat → Int)) (i j : Nat) :
    powPS2 P 1 i j = P i j := by
  change mulPS2 onePS2 P i j = P i j
  apply Prod.ext
  · simp [mulPS2, mulR, onePS2, oneR, zeroR, ite_and, apply_ite Prod.fst,
      ite_mul, Finset.sum_ite_eq']
  · funext k
    simp [mulPS2, mulR, onePS2, oneR, zeroR, ite_and, apply_ite Prod.fst,
      apply_ite Prod.snd, ite_mul, Finset.sum_ite_eq']

lemma sum_shift (f : Nat → Nat → Int) (i j u v : Nat) :
    (∑ p ∈ range (i+1), ∑ q ∈ range (j+1),
      if i-p = u ∧ j-q = v then f p q else 0) =
      if u ≤ i ∧ v ≤ j then f (i-u) (j-v) else 0 := by
  by_cases hu : u ≤ i <;> by_cases hv : v ≤ j
  · rw [if_pos ⟨hu,hv⟩]
    trans ∑ p ∈ range (i+1), ∑ q ∈ range (j+1),
        if p = i-u then (if q = j-v then f p q else 0) else 0
    · apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      have hp' := mem_range.mp hp
      have hq' := mem_range.mp hq
      simp only [show (i-p = u) ↔ p = i-u by omega, show (j-q = v) ↔ q = j-v by omega, ite_and]
    · simp [Finset.sum_ite_eq', Nat.lt_succ_of_le (Nat.sub_le _ _)]
  all_goals
    rw [if_neg (by tauto)]
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    exact if_neg (by omega)

def scalar (z : Int) (i j : Nat) : Int :=
  (if i = 1 ∧ j = 0 then 1 else 0) + (if i = 0 ∧ j = 1 then z else 0)

lemma pow_fst (P : Nat → Nat → Int × (Nat → Int)) (z : Int)
    (hP : ∀ i j, (P i j).1 = scalar z i j) (m i j : Nat) :
    (powPS2 P m i j).1 = if m = i+j then (m.choose i : Int) * z^j else 0 := by
  induction m generalizing i j with
  | zero =>
    cases i <;> cases j <;> simp [powPS2, onePS2, oneR, zeroR]
  | succ m ih =>
    change (mulPS2 (powPS2 P m) P i j).1 = _
    simp only [mulPS2, sum_fst, mulR, hP, scalar, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
    rw [sum_shift, sum_shift]
    simp only [Nat.zero_le, and_true, true_and, Nat.sub_zero, ih]
    cases i <;> cases j <;>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, if_true, if_false,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_add,
        Nat.add_succ, Nat.succ.injEq, Nat.succ_ne_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, pow_zero, zero_add, add_zero, Nat.choose_succ_succ] <;>
      split <;> simp_all [add_mul, pow_succ, mul_assoc]

lemma comp_formula (s : Nat → Int × (Nat → Int)) (P : Nat → Nat → Int × (Nat → Int))
    (z : Int) (hP : ∀ i j, (P i j).1 = scalar z i j)
    (hs : s 1 = oneR) (hs' : ∀ k, (s (k+2)).1 = 0) (i j : Nat) :
    compPS2 s P i j = if i+j = 0 then zeroR else
      addR (P i j) (if i+j = 1 then zeroR else
        (0, fun k => ((i+j).choose i : Int) * z^j * (s (i+j)).2 k)) := by
  generalize hd : i + j = d
  cases d with
  | zero => simp [compPS2, hd, sumR]
  | succ d =>
    have hscalar (k : Nat) : (powPS2 P (k+2) i j).1 =
        if k+1 = d then ((d+1).choose i : Int) * z^j else 0 := by
      rw [pow_fst P z hP, hd]
      by_cases h : k+1 = d
      · simp [h, show k+2 = d+1 by omega]
      · simp [h, show k+2 ≠ d+1 by omega]
    apply Prod.ext
    · simp [compPS2, hd, addR, Finset.sum_range_succ', hs, hs', mulR, pow_one_coeff,
        oneR, zeroR, apply_ite Prod.fst]
    · funext k
      simp only [compPS2, hd, sum_snd, Finset.sum_range_succ' _ d,
        hs, hs', mulR, oneR, zero_mul, one_mul, mul_zero, add_zero, zero_add, pow_one_coeff,
        Nat.succ_ne_zero, if_false, addR, hscalar, ite_mul, apply_ite Prod.snd,
        apply_ite (fun f : Nat → Int => f k)]
      cases d with
      | zero => simp [zeroR]
      | succ d =>
        simp [Finset.sum_ite_eq', Finset.mem_range, add_comm]

lemma exp_scalar (i j : Nat) : (expX i j).1 = scalar 0 i j := by
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;>
    simp [expX, expCoeff, scalar, hi, hj, zeroR, oneR, basisB, apply_ite Prod.fst]

lemma log_scalar (i j : Nat) : (logX i j).1 = scalar 0 i j := by
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;>
    simp [logX, logCoeff, scalar, hi, hj, zeroR, oneR, negBasisB, apply_ite Prod.fst]

lemma two_scalar (i j : Nat) : (logXplusLogY i j).1 = scalar 1 i j := by
  change (logX i j).1 + (logX j i).1 = _
  simp [log_scalar, scalar, and_comm]

lemma exp_one : expCoeff 1 = oneR := rfl
lemma log_one : logCoeff 1 = oneR := rfl
lemma exp_tail (k : Nat) : (expCoeff (k+2)).1 = 0 := rfl
lemma log_tail (k : Nat) : (logCoeff (k+2)).1 = 0 := rfl

lemma inverse_log (i j : Nat) :
    compPS2 expCoeff logX i j = if i = 1 ∧ j = 0 then oneR else zeroR := by
  rw [comp_formula _ _ 0 log_scalar exp_one exp_tail]
  cases j with
  | zero =>
    by_cases hi : i = 0 ∨ i = 1
    · rcases hi with rfl | rfl <;> rfl
    · simp [show i ≠ 0 by tauto, show i ≠ 1 by tauto, logX, logCoeff, expCoeff,
        zeroR, basisB, negBasisB, addR]
      funext k
      split <;> simp
  | succ j =>
    simp [logX, zeroR, addR, zero_pow (Nat.succ_ne_zero _)]

lemma inverse_exp (i j : Nat) :
    compPS2 logCoeff expX i j = if i = 1 ∧ j = 0 then oneR else zeroR := by
  rw [comp_formula _ _ 0 exp_scalar log_one log_tail]
  cases j with
  | zero =>
    by_cases hi : i = 0 ∨ i = 1
    · rcases hi with rfl | rfl <;> rfl
    · simp [show i ≠ 0 by tauto, show i ≠ 1 by tauto, expX, logCoeff, expCoeff,
        zeroR, basisB, negBasisB, addR]
      funext k
      split <;> simp
  | succ j =>
    simp [expX, zeroR, addR, zero_pow (Nat.succ_ne_zero _)]

lemma hcoeff (n i : Nat) (hn : 1 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    hFGL i (n+1-i) = (0, fun k => if k = n then (gamma n : Int) * C n i else 0) := by
  have hj : n+1-i ≠ 0 := by omega
  have hd : i+(n+1-i) = n+1 := by omega
  simp [hFGL, comp_formula _ _ 1 two_scalar exp_one exp_tail, hd,
    show n ≠ 0 by omega, show i ≠ 0 by omega, hj, logXplusLogY, zeroR, addR, expCoeff,
    basisB, mul_ite, coeff n i hi hin, B]

lemma hcrit (n : Nat) (r : Int) (hn : 1 ≤ n) :
    (r = 1 ∨ r = -1) ↔
    (hurewiczIndec n r = (gamma n : Int) ∨ hurewiczIndec n r = -(gamma n : Int)) := by
  have hg : (gamma n : Int) ≠ 0 := by exact_mod_cast (gpos n hn).ne'
  change (r = 1 ∨ r = -1) ↔
    (r * (gamma n : Int) = _ ∨ r * (gamma n : Int) = _)
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · exact Or.inl (mul_right_cancel₀ hg (by simpa using h))
    · exact Or.inr (mul_right_cancel₀ hg (by simpa using h))

lemma other_prime {p q : Nat} (hp : p.Prime) (hq : q.Prime) (h : q ≠ p) : ¬ q ∣ p :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)

lemma hprime {p t : Nat} {r : Int} (hp : p.Prime) (ht : 1 ≤ t) (hr : r = 1 ∨ r = -1) :
    (p : Int) ∣ hurewiczIndec (p^t-1) r ∧
    ¬ (((p^2 : Nat) : Int) ∣ hurewiczIndec (p^t-1) r) ∧
    (∀ q : Nat, q.Prime → q ≠ p → ¬ (q : Int) ∣ hurewiczIndec (p^t-1) r) := by
  have hs : ¬ p^2 ∣ p := fun h => by
    have h' := Nat.le_of_dvd hp.pos h
    rw [pow_two] at h'
    nlinarith [hp.two_le]
  have hn : (p ∣ p) ∧ ¬ p^2 ∣ p ∧ ∀ q : Nat, q.Prime → q ≠ p → ¬ q ∣ p :=
    ⟨dvd_rfl, hs, fun q hq h => other_prime hp hq h⟩
  unfold hurewiczIndec
  rw [prime_gamma hp ht]
  change (p : Int) ∣ r * (p : Int) ∧
    ¬ ((p^2 : Nat) : Int) ∣ r * (p : Int) ∧
    ∀ q : Nat, q.Prime → q ≠ p → ¬ (q : Int) ∣ r * (p : Int)
  rcases hr with rfl | rfl <;> simpa only [one_mul, neg_one_mul, Int.dvd_neg, Int.natCast_dvd_natCast]

lemma hother {n : Nat} {r : Int} (hn : 1 ≤ n)
    (h : ¬ ∃ p t, Nat.Prime p ∧ 1 ≤ t ∧ n + 1 = p ^ t) (hr : r = 1 ∨ r = -1) :
    (hurewiczIndec n r = 1 ∨ hurewiczIndec n r = -1) ∧
      ∀ p : Nat, p.Prime → ¬ (p : Int) ∣ hurewiczIndec n r := by
  have hp (p : Nat) (hprime : p.Prime) : ¬ (p : Int) ∣ (1 : Int) := by
    intro hd
    exact hprime.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))
  rcases hr with rfl | rfl <;> simpa [hurewiczIndec, other_gamma hn h] using hp

end OMA.P_mo_343558

open OMA.P_mo_343558

theorem OMA.solution : type_of% @OMA.S_mo_343558.main := by
  refine ⟨?_, ?_, fun n => other_gamma, ?_, inverse_log, inverse_exp, hcoeff,
    hcrit, fun p t r => hprime, fun n r => hother⟩
  · intro p q t s hp hq ht hs h
    have hp' := pow_pos hp.pos t
    have hq' := pow_pos hq.pos s
    exact hp.pow_inj' hq (by omega) (by omega) (by omega)
  · intro p t hp ht
    refine ⟨prime_gamma hp ht, fun i hi hin => hp.dvd_choose_pow (by omega) (by omega),
      square_ndvd hp ht, ?_⟩
    intro q hq hne
    rw [Nat.choose_one_right]
    exact fun h => other_prime hp hq hne (hq.dvd_of_dvd_pow h)
  · intro n hn
    exact ⟨fun i => coeff n i, cocycle n hn, fun c => cocycle_basis n hn c⟩
