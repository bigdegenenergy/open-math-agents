import OMAStatements.S_mo_333571
import Mathlib.Tactic

open OMA.S_mo_333571

namespace OMA.P_mo_333571

/-! Basic QVec helpers -/

lemma add_right_neg (V : QVec) (a : V.Carrier) : V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

lemma add_zero (V : QVec) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

lemma eq_neg_of_add_eq_zero (V : QVec) {a b : V.Carrier} (h : V.add a b = V.zero) :
    a = V.neg b := by
  calc a = V.add a V.zero := (add_zero V a).symm
    _ = V.add a (V.add b (V.neg b)) := by rw [add_right_neg]
    _ = V.add (V.add a b) (V.neg b) := (V.add_assoc a b (V.neg b)).symm
    _ = V.add V.zero (V.neg b) := by rw [h]
    _ = V.neg b := V.zero_add _

lemma neg_zero (V : QVec) : V.neg V.zero = V.zero := by
  exact (eq_neg_of_add_eq_zero V (V.zero_add V.zero)).symm

lemma neg_neg (V : QVec) (a : V.Carrier) : V.neg (V.neg a) = a := by
  exact (eq_neg_of_add_eq_zero V (add_right_neg V a)).symm

lemma neg_add (V : QVec) (a b : V.Carrier) :
    V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
  refine (eq_neg_of_add_eq_zero V ?_).symm
  rw [V.add_assoc, V.add_comm a b, ← V.add_assoc (V.neg b) b a, V.add_left_neg,
    V.zero_add, V.add_left_neg]

lemma neg_smul (V : QVec) (r : Rat) (a : V.Carrier) :
    V.neg (V.smul r a) = V.smul r (V.neg a) := by
  refine (eq_neg_of_add_eq_zero V ?_).symm
  rw [← V.smul_add, V.add_left_neg, V.smul_zero]

lemma smul_neg_coeff (V : QVec) (r : Rat) (a : V.Carrier) :
    V.smul (-r) a = V.neg (V.smul r a) := by
  refine eq_neg_of_add_eq_zero V ?_
  rw [← V.add_smul, neg_add_cancel, V.zero_smul]

lemma lin_map_neg {V : QVec} (A : LinEnd V) (a : V.Carrier) :
    A.fn (V.neg a) = V.neg (A.fn a) := by
  refine eq_neg_of_add_eq_zero V ?_
  rw [← A.map_add, V.add_left_neg, A.map_zero]

/-! Combinatorial and Rational Helpers -/

lemma fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

lemma fact_ne_zero (n : Nat) : (fact n : Rat) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fact_pos n))

lemma ratPow_add (s : Rat) (a b : Nat) :
    ratPow s (a + b) = ratPow s a * ratPow s b := by
  induction a with
  | zero => simp [ratPow]
  | succ a ih => rw [Nat.succ_add, ratPow, ratPow, ih, mul_assoc]

lemma choose_mul_fact (i k : Nat) (h : i ≤ k) :
    Nat.choose k i * fact i * fact (k - i) = fact k := by
  induction k generalizing i with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi
    simp [fact]
  | succ k ih =>
    cases i with
    | zero => simp [fact]
    | succ i =>
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · have hik : i = k := Nat.succ.inj heq
        subst hik
        simp [fact]
      · have hik : i ≤ k := Nat.le_of_succ_le_succ h
        have hi1k : i + 1 ≤ k := Nat.le_of_lt_succ hlt
        have h1 := ih i hik
        have h2 := ih (i + 1) hi1k
        have hsub : k - i = (k - (i + 1)) + 1 := by omega
        have hfact : fact (k - i) = (k - (i + 1) + 1) * fact (k - (i + 1)) := by rw [hsub, fact]
        rw [Nat.choose_succ_succ]
        calc (Nat.choose k i + Nat.choose k (i + 1)) * fact (i + 1) * fact (k + 1 - (i + 1))
            = (Nat.choose k i * ((i + 1) * fact i) + Nat.choose k (i + 1) * fact (i + 1)) *
                fact (k - i) := by
              rw [Nat.succ_sub_succ, Nat.add_mul, fact]
          _ = (i + 1) * (Nat.choose k i * fact i * fact (k - i)) +
                (k - i) * (Nat.choose k (i + 1) * fact (i + 1) * fact (k - (i + 1))) := by
              rw [Nat.add_mul]
              congr 1
              · ring
              · rw [hfact, hsub]
                ring
          _ = (i + 1) * fact k + (k - i) * fact k := by rw [h1, h2]
          _ = (k + 1) * fact k := by
              rw [← Nat.add_mul]
              congr 1
              omega
          _ = fact (k + 1) := rfl

lemma rat_choose_div_fact (i k : Nat) (h : i ≤ k) :
    (Nat.choose k i : Rat) * (fact k : Rat)⁻¹ =
      (fact i : Rat)⁻¹ * (fact (k - i) : Rat)⁻¹ := by
  have h1 : (fact i : Rat) ≠ 0 := fact_ne_zero i
  have h2 : (fact (k - i) : Rat) ≠ 0 := fact_ne_zero (k - i)
  have h3 : (fact k : Rat) ≠ 0 := fact_ne_zero k
  have hm : (Nat.choose k i : Rat) * (fact i : Rat) * (fact (k - i) : Rat) = (fact k : Rat) := by
    exact_mod_cast choose_mul_fact i k h
  field_simp [h1, h2, h3]
  linarith [hm]

/-! Iteration and Linear Sums -/

lemma iterEnd_zero (V : QVec) (x : LinEnd V) (n : Nat) : iterEnd x n V.zero = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterEnd, ih, x.map_zero]

lemma iterEnd_add_arg (V : QVec) (x : LinEnd V) (n : Nat) (u v : V.Carrier) :
    iterEnd x n (V.add u v) = V.add (iterEnd x n u) (iterEnd x n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterEnd, ih, x.map_add]

lemma iterEnd_smul_arg (V : QVec) (x : LinEnd V) (n : Nat) (r : Rat) (v : V.Carrier) :
    iterEnd x n (V.smul r v) = V.smul r (iterEnd x n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterEnd, ih, x.map_smul]

lemma iterEnd_add (V : QVec) (x : LinEnd V) (m n : Nat) (v : V.Carrier) :
    iterEnd x (m + n) v = iterEnd x m (iterEnd x n v) := by
  induction m with
  | zero => simp [iterEnd]
  | succ m ih => rw [Nat.succ_add, iterEnd, ih, iterEnd]

lemma iterEnd_eq_zero_of_le (V : QVec) (x : LinEnd V) {n k : Nat} {v : V.Carrier}
    (hn : iterEnd x n v = V.zero) (hle : n ≤ k) : iterEnd x k v = V.zero := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, iterEnd_add, hn, iterEnd_zero]

def sumIter {V : QVec} (x : LinEnd V) (a : Nat → Rat) : Nat → V.Carrier → V.Carrier
  | 0, _ => V.zero
  | n + 1, v => V.add (sumIter x a n v) (V.smul (a n) (iterEnd x n v))

lemma truncExp_eq_sumIter {V : QVec} (x : LinEnd V) (t : Rat) (n : Nat) (v : V.Carrier) :
    truncExp x t n v = sumIter x (fun j => ratPow t j * (fact j : Rat)⁻¹) n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [truncExp, sumIter, ih]

lemma sumIter_add_coeff {V : QVec} (x : LinEnd V) (a b : Nat → Rat) (n : Nat) (v : V.Carrier) :
    V.add (sumIter x a n v) (sumIter x b n v) = sumIter x (fun k => a k + b k) n v := by
  induction n with
  | zero => simp [sumIter, V.zero_add]
  | succ n ih =>
    simp only [sumIter, ← ih, V.add_smul]
    rw [V.add_assoc, V.add_assoc]
    congr 1
    rw [← V.add_assoc (V.smul (a n) _), V.add_comm (V.smul (a n) _), V.add_assoc]

lemma sumIter_smul_coeff {V : QVec} (x : LinEnd V) (c : Rat) (a : Nat → Rat) (n : Nat)
    (v : V.Carrier) :
    V.smul c (sumIter x a n v) = sumIter x (fun k => c * a k) n v := by
  induction n with
  | zero => simp [sumIter, V.smul_zero]
  | succ n ih => simp [sumIter, ih, V.smul_add, ← V.mul_smul]

lemma sumIter_congr {V : QVec} (x : LinEnd V) (a b : Nat → Rat) (n : Nat) (v : V.Carrier)
    (h : ∀ k, k < n → a k = b k) : sumIter x a n v = sumIter x b n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumIter]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

lemma sumIter_eq_zero_of_zero {V : QVec} (x : LinEnd V) (n : Nat) (v : V.Carrier) :
    sumIter x (fun _ => 0) n v = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumIter, ih, V.zero_smul, V.zero_add]

lemma sumIter_eq_of_le {V : QVec} (x : LinEnd V) (a : Nat → Rat) {n₁ n₂ : Nat} {v : V.Carrier}
    (h0 : iterEnd x n₁ v = V.zero) (hle : n₁ ≤ n₂) :
    sumIter x a n₂ v = sumIter x a n₁ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, sumIter, ih (Nat.le_add_right n₁ d)]
    have hz : iterEnd x (n₁ + d) v = V.zero := iterEnd_eq_zero_of_le V x h0 (Nat.le_add_right n₁ d)
    rw [hz, V.smul_zero, add_zero]

def shiftCoeff (b : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => b k

lemma fn_sumIter_eq_shift {V : QVec} (x : LinEnd V) (b : Nat → Rat) (n : Nat) (v : V.Carrier) :
    x.fn (sumIter x b n v) = sumIter x (shiftCoeff b) (n + 1) v := by
  induction n with
  | zero =>
    simp [sumIter, shiftCoeff, x.map_zero, V.zero_smul, V.zero_add]
  | succ n ih =>
    rw [sumIter, x.map_add, x.map_smul, ih, sumIter]
    rfl

lemma fn_sumIter {V : QVec} (x : LinEnd V) (b : Nat → Rat) {n : Nat} {v : V.Carrier}
    (h0 : iterEnd x n v = V.zero) :
    x.fn (sumIter x b n v) = sumIter x (shiftCoeff b) n v := by
  rw [fn_sumIter_eq_shift, sumIter, h0, V.smul_zero, add_zero]

def shiftIter : Nat → (Nat → Rat) → Nat → Rat
  | 0, b => b
  | m + 1, b => shiftIter m (shiftCoeff b)

lemma shiftIter_succ_right (m : Nat) (b : Nat → Rat) :
    shiftIter (m + 1) b = shiftCoeff (shiftIter m b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => rw [shiftIter, ih, shiftIter]

lemma iterEnd_sumIter {V : QVec} (x : LinEnd V) (b : Nat → Rat) {n : Nat} {v : V.Carrier}
    (h0 : iterEnd x n v = V.zero) (m : Nat) :
    iterEnd x m (sumIter x b n v) = sumIter x (shiftIter m b) n v := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [iterEnd, ih, fn_sumIter x _ h0, shiftIter_succ_right]

lemma iterate_shiftCoeff (m : Nat) (b : Nat → Rat) (k : Nat) :
    shiftIter m b k = if k < m then 0 else b (k - m) := by
  induction m generalizing k with
  | zero => simp [shiftIter]
  | succ m ih =>
    rw [shiftIter_succ_right]
    cases k with
    | zero => simp [shiftCoeff]
    | succ k =>
      simp only [shiftCoeff, ih]
      by_cases h : k < m
      · have h1 : k + 1 < m + 1 := Nat.succ_lt_succ h
        simp [h, h1]
      · have h1 : ¬ (k + 1 < m + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp [h, h1, Nat.succ_sub_succ]

def convUpTo (a b : Nat → Rat) : Nat → Nat → Rat
  | 0, _ => 0
  | m + 1, k => convUpTo a b m k + if k < m then 0 else a m * b (k - m)

lemma sumIter_sumIter {V : QVec} (x : LinEnd V) (a b : Nat → Rat) {n : Nat} {v : V.Carrier}
    (h0 : iterEnd x n v = V.zero) (m : Nat) :
    sumIter x a m (sumIter x b n v) = sumIter x (convUpTo a b m) n v := by
  induction m with
  | zero =>
    simp [sumIter, convUpTo]
    exact (sumIter_eq_zero_of_zero x n v).symm
  | succ m ih =>
    rw [sumIter, ih, iterEnd_sumIter x b h0 m]
    have hcoeff : sumIter x (shiftIter m b) n v =
        sumIter x (fun k => if k < m then 0 else b (k - m)) n v :=
      sumIter_congr x _ _ n v (fun k _ => iterate_shiftCoeff m b k)
    rw [hcoeff, sumIter_smul_coeff, sumIter_add_coeff]
    apply sumIter_congr
    intro k _
    by_cases hk : k < m
    · simp [convUpTo, hk]
    · simp [convUpTo, hk]

lemma convUpTo_exp (s t : Rat) (m k : Nat) :
    convUpTo (fun i => ratPow s i * (fact i : Rat)⁻¹)
      (fun j => ratPow t j * (fact j : Rat)⁻¹) m k =
      convUpTo (fun i => ratPow s i * (fact i : Rat)⁻¹)
        (fun j => ratPow t j * (fact j : Rat)⁻¹) (min m (k + 1)) k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m ≤ k
    · have hmin : min (m + 1) (k + 1) = m + 1 := Nat.min_eq_left (Nat.succ_le_succ h)
      rw [hmin]
    · have hlt : k < m := Nat.lt_of_not_le h
      have hmin1 : min (m + 1) (k + 1) = k + 1 := Nat.min_eq_right (Nat.le_of_lt (Nat.succ_lt_succ hlt))
      have hmin2 : min m (k + 1) = k + 1 := Nat.min_eq_right (Nat.succ_le_of_lt hlt)
      rw [convUpTo, if_pos hlt, Rat.add_zero, ih, hmin1, hmin2]

def binomPrefix (s t : Rat) (k : Nat) : Nat → Rat
  | 0 => 0
  | m + 1 => binomPrefix s t k m + (Nat.choose k m : Rat) * ratPow s m * ratPow t (k - m)

lemma convUpTo_eq_binomPrefix (s t : Rat) (k m : Nat) (hm : m ≤ k + 1) :
    convUpTo (fun i => ratPow s i * (fact i : Rat)⁻¹)
      (fun j => ratPow t j * (fact j : Rat)⁻¹) m k =
      binomPrefix s t k m * (fact k : Rat)⁻¹ := by
  induction m with
  | zero => simp [convUpTo, binomPrefix]
  | succ m ih =>
    have hmk : m ≤ k := Nat.le_of_succ_le_succ hm
    have hlt : ¬ (k < m) := Nat.not_lt_of_le hmk
    rw [convUpTo, if_neg hlt, ih (Nat.le_of_succ_le hm), binomPrefix, add_mul]
    congr 1
    rw [mul_assoc (Nat.choose k m : Rat), mul_assoc (Nat.choose k m : Rat),
      mul_comm (ratPow s m * ratPow t (k - m)) (fact k : Rat)⁻¹,
      ← mul_assoc (Nat.choose k m : Rat), rat_choose_div_fact m k hmk]
    ring

lemma binomPrefix_eq_pow_aux (s t : Rat) (k m : Nat) (hm : m ≤ k) :
    binomPrefix s t (k + 1) (m + 1) =
      s * binomPrefix s t k m + t * binomPrefix s t k (m + 1) := by
  induction m with
  | zero =>
    simp [binomPrefix, ratPow]
  | succ m ih =>
    have hmk : m ≤ k := Nat.le_of_succ_le hm
    have ih' := ih hmk
    have hL : binomPrefix s t k (m + 1) =
        binomPrefix s t k m + (Nat.choose k m : Rat) * ratPow s m * ratPow t (k - m) := rfl
    have hR : binomPrefix s t k (m + 2) =
        binomPrefix s t k (m + 1) +
          (Nat.choose k (m + 1) : Rat) * ratPow s (m + 1) * ratPow t (k - (m + 1)) := rfl
    conv_lhs => rw [binomPrefix]
    rw [ih']
    conv_rhs => rw [hL, hR]
    have hchoose : (Nat.choose (k + 1) (m + 1) : Rat) =
        (Nat.choose k m : Rat) + (Nat.choose k (m + 1) : Rat) := by
      exact_mod_cast Nat.choose_succ_succ k m
    have hsub1 : k + 1 - (m + 1) = k - m := Nat.succ_sub_succ k m
    have hsub2 : k - m = (k - (m + 1)) + 1 := by omega
    rw [hchoose, hsub1]
    have hp1 : ratPow s (m + 1) = s * ratPow s m := rfl
    have hp2 : ratPow t (k - m) = t * ratPow t (k - (m + 1)) := by rw [hsub2, ratPow]
    rw [hp1, hp2]
    ring

lemma binomPrefix_eq_pow (s t : Rat) (k : Nat) :
    binomPrefix s t k (k + 1) = ratPow (s + t) k := by
  induction k with
  | zero => simp [binomPrefix, ratPow]
  | succ k ih =>
    have h1 := binomPrefix_eq_pow_aux s t k k (le_refl k)
    rw [binomPrefix, h1, Nat.choose_self (k + 1), Nat.sub_self (k + 1)]
    have hbk : binomPrefix s t k k + ratPow s k * ratPow t 0 = binomPrefix s t k (k + 1) := by
      rw [binomPrefix, Nat.choose_self k, Nat.cast_one, Nat.sub_self k, one_mul]
    have hp0 : ratPow t 0 = 1 := rfl
    have hps : ratPow s (k + 1) = s * ratPow s k := rfl
    calc s * binomPrefix s t k k + t * binomPrefix s t k (k + 1) +
          (1 : Rat) * ratPow s (k + 1) * ratPow t 0
        = s * (binomPrefix s t k k + ratPow s k * ratPow t 0) +
            t * binomPrefix s t k (k + 1) := by
          rw [hp0, hps]
          ring
      _ = (s + t) * binomPrefix s t k (k + 1) := by
          rw [hbk]
          ring
      _ = (s + t) * ratPow (s + t) k := by rw [ih]
      _ = ratPow (s + t) (k + 1) := rfl

/-! Part (1): Exponential one-parameter group law -/

lemma part1_exist (V : QVec) (x : LinEnd V) (hx : IsLocNilp x) (t : Rat) (v : V.Carrier) :
    ∃ w, IsExp x t v w := by
  obtain ⟨n, hn⟩ := hx v
  exact ⟨truncExp x t n v, n, hn, rfl⟩

lemma part1_unique (V : QVec) (x : LinEnd V) (t : Rat) (v w₁ w₂ : V.Carrier)
    (h1 : IsExp x t v w₁) (h2 : IsExp x t v w₂) : w₁ = w₂ := by
  obtain ⟨n₁, hn₁, rfl⟩ := h1
  obtain ⟨n₂, hn₂, rfl⟩ := h2
  rcases le_total n₁ n₂ with hle | hle
  · rw [truncExp_eq_sumIter, truncExp_eq_sumIter, sumIter_eq_of_le x _ hn₁ hle]
  · rw [truncExp_eq_sumIter, truncExp_eq_sumIter, sumIter_eq_of_le x _ hn₂ hle]

lemma truncExp_zero_succ (V : QVec) (x : LinEnd V) (m : Nat) (v : V.Carrier) :
    truncExp x 0 (m + 1) v = v := by
  induction m with
  | zero =>
    simp [truncExp, ratPow, fact, iterEnd, V.one_smul, V.zero_add]
  | succ m ih =>
    rw [truncExp]
    have hz : ratPow 0 (m + 1) = 0 := by simp [ratPow]
    rw [hz, zero_mul, V.zero_smul, add_zero]
    exact ih

lemma part1_zero (V : QVec) (x : LinEnd V) (hx : IsLocNilp x) (v : V.Carrier) :
    IsExp x 0 v v := by
  obtain ⟨n, hn⟩ := hx v
  refine ⟨n, hn, ?_⟩
  cases n with
  | zero =>
    simp [iterEnd] at hn
    simp [truncExp, hn]
  | succ m =>
    exact (truncExp_zero_succ V x m v).symm

lemma part1_comp (V : QVec) (x : LinEnd V) (s t : Rat) (v w u : V.Carrier)
    (hw : IsExp x t v w) (hu : IsExp x s w u) : IsExp x (s + t) v u := by
  obtain ⟨n, hn, rfl⟩ := hw
  obtain ⟨m, hm, rfl⟩ := hu
  have hnw : iterEnd x n (truncExp x t n v) = V.zero := by
    rw [truncExp_eq_sumIter, iterEnd_sumIter x _ hn n]
    refine (sumIter_congr x _ (fun _ => 0) n v ?_).trans (sumIter_eq_zero_of_zero x n v)
    intro k hk
    rw [iterate_shiftCoeff, if_pos hk]
  have htrunc : truncExp x s m (truncExp x t n v) = truncExp x s n (truncExp x t n v) := by
    rcases le_total m n with hle | hle
    · rw [truncExp_eq_sumIter x s, truncExp_eq_sumIter x s, sumIter_eq_of_le x _ hm hle]
    · rw [truncExp_eq_sumIter x s, truncExp_eq_sumIter x s, sumIter_eq_of_le x _ hnw hle]
  refine ⟨n, hn, ?_⟩
  rw [htrunc, truncExp_eq_sumIter, truncExp_eq_sumIter, truncExp_eq_sumIter,
    sumIter_sumIter x _ _ hn n]
  apply sumIter_congr
  intro k hk
  rw [convUpTo_exp, Nat.min_eq_right hk, convUpTo_eq_binomPrefix s t k (k + 1) (le_refl _),
    binomPrefix_eq_pow]

lemma part1 :
    ∀ (V : QVec) (x : LinEnd V), IsLocNilp x →
      (∀ t v, ∃ w, IsExp x t v w) ∧
      (∀ t v w₁ w₂, IsExp x t v w₁ → IsExp x t v w₂ → w₁ = w₂) ∧
      (∀ v, IsExp x 0 v v) ∧
      (∀ s t v w u, IsExp x t v w → IsExp x s w u → IsExp x (s + t) v u) := by
  intro V x hx
  exact ⟨part1_exist V x hx, part1_unique V x, part1_zero V x hx, part1_comp V x⟩

/-! General ad-nilpotent conjugation lemma (for Parts 2 and 3) -/

def zeroEnd (V : QVec) : LinEnd V where
  fn := fun _ => V.zero
  map_zero := rfl
  map_add := fun _ _ => (V.zero_add V.zero).symm
  map_smul := fun _ _ => (V.smul_zero _).symm

def adOp {V : QVec} (x y : LinEnd V) : Nat → LinEnd V
  | 0 => y
  | k + 1 => commEnd x (adOp x y k)

def truncAdExp {V : QVec} (x y : LinEnd V) (t : Rat) : Nat → LinEnd V
  | 0 => zeroEnd V
  | m + 1 => addEnd (truncAdExp x y t m)
      (smulEnd (ratPow t m * (fact m : Rat)⁻¹) (adOp x y m))

lemma adOp_zero_of_le {V : QVec} (x y : LinEnd V) {M m : Nat}
    (hM : ∀ u, (adOp x y M).fn u = V.zero) (hle : M ≤ m) :
    ∀ u, (adOp x y m).fn u = V.zero := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact hM
  | succ d ih =>
    intro u
    rw [← Nat.add_assoc, adOp, commEnd, addEnd, negEnd, compEnd, compEnd]
    have ih1 := ih (Nat.le_add_right M d)
    simp [ih1, x.map_zero, neg_zero, V.zero_add]

lemma commEnd_apply_cancel {V : QVec} (x z : LinEnd V) (u : V.Carrier) :
    x.fn (z.fn u) = V.add (z.fn (x.fn u)) ((commEnd x z).fn u) := by
  simp only [commEnd, addEnd, negEnd, compEnd]
  rw [V.add_comm (z.fn (x.fn u)), V.add_assoc, V.add_left_neg, add_zero]

def leibnizSum {V : QVec} (x y : LinEnd V) (n : Nat) : Nat → V.Carrier → V.Carrier
  | 0, _ => V.zero
  | m + 1, v => V.add (leibnizSum x y n m v)
      (V.smul (Nat.choose n m : Rat) ((adOp x y m).fn (iterEnd x (n - m) v)))

lemma fn_leibnizSum_aux {V : QVec} (x y : LinEnd V) (n k : Nat) (v : V.Carrier)
    (hk : k ≤ n + 1) :
    x.fn (leibnizSum x y n k v) =
      V.add (leibnizSum x y (n + 1) k v)
        (if k = 0 then V.zero
         else V.smul (Nat.choose n (k - 1) : Rat)
           ((adOp x y k).fn (iterEnd x (n + 1 - k) v))) := by
  induction k with
  | zero =>
    simp [leibnizSum, x.map_zero, V.zero_add]
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
    rw [leibnizSum, x.map_add, x.map_smul, ih (Nat.le_of_succ_le hk)]
    have hsub1 : (n - k).succ = n + 1 - k := by omega
    have hcomm : x.fn ((adOp x y k).fn (iterEnd x (n - k) v)) =
        V.add ((adOp x y k).fn (iterEnd x (n + 1 - k) v))
          ((adOp x y (k + 1)).fn (iterEnd x (n + 1 - (k + 1)) v)) := by
      rw [commEnd_apply_cancel x (adOp x y k), ← iterEnd, hsub1, Nat.succ_sub_succ]
      rfl
    rw [hcomm, V.smul_add]
    cases k with
    | zero =>
      simp [leibnizSum, Nat.choose_zero_right, V.zero_add, add_zero]
    | succ k =>
      have hchoose : (Nat.choose (n + 1) (k + 1) : Rat) =
          (Nat.choose n k : Rat) + (Nat.choose n (k + 1) : Rat) := by
        exact_mod_cast Nat.choose_succ_succ n k
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, leibnizSum, hchoose, V.add_smul]
      set B := V.smul (Nat.choose n k : Rat) ((adOp x y (k + 1)).fn (iterEnd x (n + 1 - (k + 1)) v))
      set C := V.smul (Nat.choose n (k + 1) : Rat) ((adOp x y (k + 1)).fn (iterEnd x (n + 1 - (k + 1)) v))
      set D := V.smul (Nat.choose n (k + 1) : Rat) ((adOp x y (k + 2)).fn (iterEnd x (n + 1 - (k + 2)) v))
      rw [V.add_assoc _ B (V.add C D), ← V.add_assoc B C D, ← V.add_assoc _ (V.add B C) D]

lemma iterEnd_apply_eq_leibnizSum {V : QVec} (x y : LinEnd V) (n : Nat) (v : V.Carrier) :
    iterEnd x n (y.fn v) = leibnizSum x y n (n + 1) v := by
  induction n with
  | zero =>
    simp [iterEnd, leibnizSum, adOp, V.one_smul, V.zero_add]
  | succ n ih =>
    rw [iterEnd, ih, fn_leibnizSum_aux x y n (n + 1) v (le_refl _)]
    conv_rhs => rw [leibnizSum]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.choose_self,
      Nat.cast_one, Nat.sub_self]

def rowSum {V : QVec} (f : Nat → Nat → V.Carrier) (m : Nat) : Nat → V.Carrier
  | 0 => V.zero
  | n + 1 => V.add (rowSum f m n) (f m n)

def rectSum {V : QVec} (f : Nat → Nat → V.Carrier) : Nat → Nat → V.Carrier
  | 0, _ => V.zero
  | m + 1, n => V.add (rectSum f m n) (rowSum f m n)

def diagRow {V : QVec} (f : Nat → Nat → V.Carrier) (n : Nat) : Nat → V.Carrier
  | 0 => V.zero
  | m + 1 => V.add (diagRow f n m) (f m (n - m))

def diagSum {V : QVec} (f : Nat → Nat → V.Carrier) : Nat → V.Carrier
  | 0 => V.zero
  | k + 1 => V.add (diagSum f k) (diagRow f k (k + 1))

def triSum {V : QVec} (f : Nat → Nat → V.Carrier) (K : Nat) : Nat → V.Carrier
  | 0 => V.zero
  | m + 1 => V.add (triSum f K m) (rowSum f m (K - m))

lemma rowSum_zero {V : QVec} (f : Nat → Nat → V.Carrier) (m n : Nat)
    (hf : ∀ j, j < n → f m j = V.zero) : rowSum f m n = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowSum, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf n (Nat.lt_succ_self n),
      V.zero_add]

lemma rowSum_eq_of_zero {V : QVec} (f : Nat → Nat → V.Carrier) (m n₁ n₂ : Nat)
    (hle : n₁ ≤ n₂) (hf : ∀ j, n₁ ≤ j → f m j = V.zero) :
    rowSum f m n₂ = rowSum f m n₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, rowSum, ih (Nat.le_add_right n₁ d), hf (n₁ + d) (Nat.le_add_right n₁ d),
      add_zero]

lemma triSum_step_aux {V : QVec} (f : Nat → Nat → V.Carrier) (K M : Nat) (hM : M ≤ K) :
    triSum f (K + 1) M = V.add (triSum f K M) (diagRow f K M) := by
  induction M with
  | zero =>
    simp [triSum, diagRow, V.zero_add]
  | succ M ih =>
    have hMK : M ≤ K := Nat.le_of_succ_le hM
    rw [triSum, ih hMK, triSum, diagRow]
    have hsub : K + 1 - M = (K - M) + 1 := by omega
    rw [hsub, rowSum]
    set A := triSum f K M
    set B := diagRow f K M
    set C := rowSum f M (K - M)
    set D := f M (K - M)
    rw [V.add_assoc A B (V.add C D), ← V.add_assoc B C D, V.add_comm B C,
      V.add_assoc C B D, ← V.add_assoc A C (V.add B D)]

lemma diagSum_eq_triSum {V : QVec} (f : Nat → Nat → V.Carrier) (K : Nat) :
    diagSum f K = triSum f K K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h1 : K + 1 - K = 1 := by omega
    rw [diagSum, ih, triSum, h1, rowSum, rowSum, V.zero_add,
      triSum_step_aux f K K (le_refl K), diagRow, Nat.sub_self, V.add_assoc]

lemma triSum_eq_rectSum {V : QVec} (f : Nat → Nat → V.Carrier) (M N : Nat)
    (hfM : ∀ m j, M ≤ m → f m j = V.zero)
    (hfN : ∀ m j, N ≤ j → f m j = V.zero) :
    triSum f (N + M) (N + M) = rectSum f M N := by
  have h1 : triSum f (N + M) (N + M) = triSum f (N + M) M := by
    have hgen : ∀ d, triSum f (N + M) (M + d) = triSum f (N + M) M := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, triSum, ih,
          rowSum_zero _ _ _ (fun j _ => hfM (M + d) j (Nat.le_add_right M d)), add_zero]
    conv_lhs => arg 3; rw [Nat.add_comm N M]
    exact hgen N
  rw [h1]
  clear h1
  induction M with
  | zero => rfl
  | succ M' _ =>
    rw [triSum, rectSum]
    have htri : ∀ m, m ≤ M' → triSum f (N + (M' + 1)) m = rectSum f m N := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [triSum, rectSum, ihm (Nat.le_of_succ_le hm)]
        congr 1
        apply rowSum_eq_of_zero
        · omega
        · intro j hj
          exact hfN m j hj
    rw [htri M' (le_refl M')]
    congr 1
    apply rowSum_eq_of_zero
    · omega
    · intro j hj
      exact hfN M' j hj

lemma rectSum_eq_truncAdExp {V : QVec} (x y : LinEnd V) (t : Rat) (M N : Nat) (v : V.Carrier) :
    (truncAdExp x y t M).fn (truncExp x t N v) =
      rectSum (fun m j =>
        V.smul ((ratPow t m * (fact m : Rat)⁻¹) * (ratPow t j * (fact j : Rat)⁻¹))
          ((adOp x y m).fn (iterEnd x j v))) M N := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [truncAdExp, addEnd, smulEnd, rectSum]
    change V.add ((truncAdExp x y t M).fn (truncExp x t N v))
      (V.smul (ratPow t M * (fact M : Rat)⁻¹) ((adOp x y M).fn (truncExp x t N v))) = _
    rw [ih]
    congr 1
    clear ih
    induction N with
    | zero => simp [truncExp, rowSum, (adOp x y M).map_zero, V.smul_zero]
    | succ N ihN =>
      rw [truncExp, rowSum, (adOp x y M).map_add, (adOp x y M).map_smul,
        V.smul_add, ihN, ← V.mul_smul]

lemma diagSum_eq_truncExp_leibniz {V : QVec} (x y : LinEnd V) (t : Rat) (K : Nat) (v : V.Carrier) :
    truncExp x t K (y.fn v) =
      diagSum (fun m j =>
        V.smul ((ratPow t m * (fact m : Rat)⁻¹) * (ratPow t j * (fact j : Rat)⁻¹))
          ((adOp x y m).fn (iterEnd x j v))) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [truncExp, diagSum, ih, iterEnd_apply_eq_leibnizSum]
    congr 1
    have hsmul : ∀ m, m ≤ K + 1 →
        V.smul (ratPow t K * (fact K : Rat)⁻¹) (leibnizSum x y K m v) =
          diagRow (fun m j =>
            V.smul ((ratPow t m * (fact m : Rat)⁻¹) * (ratPow t j * (fact j : Rat)⁻¹))
              ((adOp x y m).fn (iterEnd x j v))) K m := by
      intro m hm
      induction m with
      | zero => simp [leibnizSum, diagRow, V.smul_zero]
      | succ m ihm =>
        have hmK : m ≤ K := Nat.le_of_succ_le_succ hm
        rw [leibnizSum, V.smul_add, ihm (Nat.le_of_succ_le hm), diagRow]
        congr 1
        rw [← V.mul_smul]
        congr 1
        have hadd : m + (K - m) = K := Nat.add_sub_cancel' hmK
        have hpow : ratPow t K = ratPow t m * ratPow t (K - m) := by
          conv_lhs => rw [← hadd, ratPow_add]
        calc ratPow t K * (fact K : Rat)⁻¹ * (Nat.choose K m : Rat)
            = (Nat.choose K m : Rat) * (fact K : Rat)⁻¹ * ratPow t K := by ring
          _ = (fact m : Rat)⁻¹ * (fact (K - m) : Rat)⁻¹ *
                (ratPow t m * ratPow t (K - m)) := by
              rw [rat_choose_div_fact m K hmK, hpow]
          _ = ratPow t m * (fact m : Rat)⁻¹ *
                (ratPow t (K - m) * (fact (K - m) : Rat)⁻¹) := by ring
    exact hsmul (K + 1) (le_refl _)

lemma IsExp_conj {V : QVec} (x y : LinEnd V) (t : Rat) (M : Nat)
    (hM : ∀ u, (adOp x y M).fn u = V.zero)
    {v w : V.Carrier} (hvw : IsExp x t v w) :
    IsExp x t (y.fn v) ((truncAdExp x y t M).fn w) := by
  obtain ⟨N, hN, rfl⟩ := hvw
  have hnilp : iterEnd x (N + M) (y.fn v) = V.zero := by
    rw [iterEnd_apply_eq_leibnizSum]
    have hzero : ∀ m, m ≤ N + M + 1 → leibnizSum x y (N + M) m v = V.zero := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [leibnizSum, ih (Nat.le_of_succ_le hm), V.zero_add]
        by_cases hMle : M ≤ m
        · rw [adOp_zero_of_le x y hM hMle, V.smul_zero]
        · have hmM : m < M := Nat.lt_of_not_le hMle
          have hNle : N ≤ N + M - m := by omega
          rw [iterEnd_eq_zero_of_le V x hN hNle, (adOp x y m).map_zero, V.smul_zero]
    exact hzero (N + M + 1) (le_refl _)
  refine ⟨N + M, hnilp, ?_⟩
  rw [diagSum_eq_truncExp_leibniz, rectSum_eq_truncAdExp, diagSum_eq_triSum]
  refine (triSum_eq_rectSum _ M N ?_ ?_).symm
  · intro m j hm
    rw [adOp_zero_of_le x y hM hm, V.smul_zero]
  · intro m j hj
    rw [iterEnd_eq_zero_of_le V x hN hj, (adOp x y m).map_zero, V.smul_zero]

/-! Part (2): Kac's Weyl reflection operator on any integrable sl₂-triple -/

lemma commEnd_congr_right {V : QVec} (A B₁ B₂ : LinEnd V) (h : ∀ u, B₁.fn u = B₂.fn u) :
    ∀ u, (commEnd A B₁).fn u = (commEnd A B₂).fn u := by
  intro u
  simp only [commEnd, addEnd, negEnd, compEnd, h]

lemma commEnd_zero_right {V : QVec} (A : LinEnd V) (u : V.Carrier) :
    (commEnd A (zeroEnd V)).fn u = V.zero := by
  simp [commEnd, addEnd, negEnd, compEnd, zeroEnd, A.map_zero, neg_zero, V.zero_add]

lemma commEnd_add_right {V : QVec} (A B C : LinEnd V) (u : V.Carrier) :
    (commEnd A (addEnd B C)).fn u =
      V.add ((commEnd A B).fn u) ((commEnd A C).fn u) := by
  simp only [commEnd, addEnd, negEnd, compEnd]
  rw [A.map_add, neg_add]
  set ab := A.fn (B.fn u)
  set ac := A.fn (C.fn u)
  set ba := B.fn (A.fn u)
  set ca := C.fn (A.fn u)
  rw [V.add_assoc, V.add_assoc]
  congr 1
  rw [← V.add_assoc ac, V.add_comm ac (V.neg ba), V.add_assoc (V.neg ba)]

lemma commEnd_neg_right {V : QVec} (A B : LinEnd V) (u : V.Carrier) :
    (commEnd A (negEnd B)).fn u = (negEnd (commEnd A B)).fn u := by
  simp only [commEnd, addEnd, negEnd, compEnd]
  rw [lin_map_neg, neg_neg, neg_add, neg_neg]

lemma commEnd_smul_right {V : QVec} (c : Rat) (A B : LinEnd V) (u : V.Carrier) :
    (commEnd A (smulEnd c B)).fn u = (smulEnd c (commEnd A B)).fn u := by
  simp only [commEnd, addEnd, negEnd, compEnd, smulEnd]
  rw [A.map_smul, V.smul_add, neg_smul]

lemma commEnd_self {V : QVec} (A : LinEnd V) (u : V.Carrier) :
    (commEnd A A).fn u = V.zero := by
  simp [commEnd, addEnd, negEnd, compEnd, add_right_neg]

lemma commEnd_antisymm {V : QVec} (A B : LinEnd V) (u : V.Carrier) :
    (commEnd A B).fn u = (negEnd (commEnd B A)).fn u := by
  simp only [commEnd, addEnd, negEnd, compEnd]
  rw [neg_add, neg_neg, V.add_comm]

lemma part2_triple_e {V : QVec} (e f h : LinEnd V) (ht : IsSl2Triple e f h)
    {v w : V.Carrier} (hvw : IsWeyl e f v w) :
    IsWeyl e f (e.fn v) ((negEnd f).fn w) := by
  rcases ht with ⟨hhe, hhf, hef⟩
  obtain ⟨v₁, v₂, h1, h2, h3⟩ := hvw
  have hfe : ∀ u, (commEnd f e).fn u = (negEnd h).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hef]
  have hfh : ∀ u, (commEnd f h).fn u = (smulEnd 2 f).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hhf]; dsimp [smulEnd]; rw [← smul_neg_coeff]; norm_num
  have heh : ∀ u, (commEnd e h).fn u = (smulEnd (-2) e).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hhe]; dsimp [smulEnd]; rw [← smul_neg_coeff]
  have hfe' : ∀ u, (adOp f e 1).fn u = (negEnd h).fn u := hfe
  have hfe2 : ∀ u, (adOp f e 2).fn u = (smulEnd (-2) f).fn u := fun u => by
    rw [adOp, commEnd_congr_right f _ _ hfe', commEnd_neg_right]
    dsimp [negEnd]
    rw [hfh]
    dsimp [smulEnd]
    rw [← smul_neg_coeff]
  have hfe3 : ∀ u, (adOp f e 3).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right f _ _ hfe2, commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  let mid : LinEnd V := addEnd (addEnd e (negEnd h)) (negEnd f)
  have h1' : IsExp f 1 (e.fn v) (mid.fn v₁) := by
    have hc := IsExp_conj f e 1 3 hfe3 h1
    have hmeq : (truncAdExp f e 1 3).fn v₁ = mid.fn v₁ := by
      change V.add (V.add (V.add V.zero (V.smul (ratPow 1 0 * (fact 0 : Rat)⁻¹) (e.fn v₁)))
          (V.smul (ratPow 1 1 * (fact 1 : Rat)⁻¹) ((adOp f e 1).fn v₁)))
          (V.smul (ratPow 1 2 * (fact 2 : Rat)⁻¹) ((adOp f e 2).fn v₁)) = mid.fn v₁
      rw [hfe', hfe2]
      simp only [addEnd, smulEnd, negEnd, mid]
      have hcoef0 : ratPow 1 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow 1 1 * (fact 1 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef2 : ratPow 1 2 * (fact 2 : Rat)⁻¹ = (1 / 2 : Rat) := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, hcoef2, V.zero_add, V.one_smul, V.one_smul, ← V.mul_smul]
      have hhalf : (1 / 2 : Rat) * (-2) = -1 := by norm_num
      rw [hhalf, smul_neg_coeff, V.one_smul]
    rwa [hmeq] at hc
  have hmid1 : ∀ u, (commEnd e mid).fn u = (addEnd (smulEnd 2 e) (negEnd h)).fn u := fun u => by
    simp only [mid]
    rw [commEnd_add_right, commEnd_add_right, commEnd_self, commEnd_neg_right,
      commEnd_neg_right]
    dsimp [negEnd]
    rw [heh, hef]
    dsimp [smulEnd]
    rw [← smul_neg_coeff, V.zero_add]
    norm_num
    rfl
  have hmid1' : ∀ u, (adOp e mid 1).fn u = (addEnd (smulEnd 2 e) (negEnd h)).fn u := hmid1
  have hmid2 : ∀ u, (adOp e mid 2).fn u = (smulEnd 2 e).fn u := fun u => by
    rw [adOp, commEnd_congr_right e _ _ hmid1', commEnd_add_right,
      commEnd_smul_right, commEnd_neg_right]
    dsimp [smulEnd, negEnd]
    rw [commEnd_self, V.smul_zero, V.zero_add, heh]
    dsimp [smulEnd]
    rw [← smul_neg_coeff]
    norm_num
  have hmid3 : ∀ u, (adOp e mid 3).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right e _ _ hmid2, commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  have h2' : IsExp e (-1) (mid.fn v₁) ((negEnd f).fn v₂) := by
    have hc := IsExp_conj e mid (-1) 3 hmid3 h2
    have hmid_eq : (truncAdExp e mid (-1) 3).fn v₂ = (negEnd f).fn v₂ := by
      change V.add (V.add (V.add V.zero (V.smul (ratPow (-1) 0 * (fact 0 : Rat)⁻¹) (mid.fn v₂)))
          (V.smul (ratPow (-1) 1 * (fact 1 : Rat)⁻¹) ((adOp e mid 1).fn v₂)))
          (V.smul (ratPow (-1) 2 * (fact 2 : Rat)⁻¹) ((adOp e mid 2).fn v₂)) = (negEnd f).fn v₂
      rw [hmid1', hmid2]
      simp only [addEnd, smulEnd, negEnd, mid]
      have hcoef0 : ratPow (-1) 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow (-1) 1 * (fact 1 : Rat)⁻¹ = -1 := by norm_num [ratPow, fact]
      have hcoef2 : ratPow (-1) 2 * (fact 2 : Rat)⁻¹ = (1 / 2 : Rat) := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, hcoef2, V.zero_add, V.one_smul, ← V.mul_smul]
      have hhalf : (1 / 2 : Rat) * 2 = 1 := by norm_num
      rw [hhalf, V.one_smul, smul_neg_coeff, V.one_smul, neg_add, neg_neg]
      have h2e : V.smul 2 (e.fn v₂) = V.add (e.fn v₂) (e.fn v₂) := by
        have h11 : (2 : Rat) = 1 + 1 := by norm_num
        rw [h11, V.add_smul, V.one_smul]
      rw [h2e, neg_add]
      set ev := e.fn v₂
      set hv := h.fn v₂
      set fv := f.fn v₂
      calc V.add (V.add (V.add (V.add ev (V.neg hv)) (V.neg fv))
            (V.add (V.add (V.neg ev) (V.neg ev)) hv)) ev
          = V.add (V.add (V.add (V.add ev (V.neg hv)) (V.neg fv))
              (V.add (V.neg ev) (V.add (V.neg ev) hv))) ev := by
            rw [V.add_assoc (V.neg ev) (V.neg ev) hv]
        _ = V.add (V.add (V.add ev (V.neg hv)) (V.neg fv))
              (V.add (V.add (V.neg ev) (V.add (V.neg ev) hv)) ev) := by
            rw [V.add_assoc]
        _ = V.add (V.add (V.add ev (V.neg hv)) (V.neg fv))
              (V.add (V.neg ev) (V.add (V.add (V.neg ev) hv) ev)) := by
            rw [V.add_assoc (V.neg ev)]
        _ = V.add (V.add (V.add ev (V.neg hv)) (V.neg fv)) (V.add (V.neg ev) hv) := by
            rw [V.add_comm (V.neg ev) hv, V.add_assoc hv (V.neg ev) ev,
              V.add_left_neg, add_zero, V.add_comm hv (V.neg ev)]
        _ = V.add (V.add ev (V.neg hv)) (V.add (V.neg fv) (V.add (V.neg ev) hv)) := by
            rw [V.add_assoc]
        _ = V.add (V.add ev (V.neg hv)) (V.add (V.add (V.neg ev) hv) (V.neg fv)) := by
            rw [V.add_comm (V.neg fv)]
        _ = V.add (V.add (V.add ev (V.neg hv)) (V.add (V.neg ev) hv)) (V.neg fv) := by
            rw [← V.add_assoc]
        _ = V.add (V.add ev (V.add (V.neg hv) (V.add (V.neg ev) hv))) (V.neg fv) := by
            rw [V.add_assoc ev]
        _ = V.add (V.add ev (V.add (V.neg ev) (V.add (V.neg hv) hv))) (V.neg fv) := by
            rw [V.add_comm (V.neg hv) (V.add (V.neg ev) hv),
              V.add_assoc (V.neg ev) hv (V.neg hv), V.add_comm hv (V.neg hv),
              ← V.add_assoc (V.neg ev)]
        _ = V.add (V.add ev (V.neg ev)) (V.neg fv) := by
            rw [V.add_left_neg, add_zero]
        _ = V.neg fv := by
            rw [add_right_neg, V.zero_add]
    rwa [hmid_eq] at hc
  have hf1 : ∀ u, (adOp f (negEnd f) 1).fn u = V.zero := fun u => by
    rw [adOp, adOp, commEnd_neg_right]; dsimp [negEnd]; rw [commEnd_self, neg_zero]
  have h3' : IsExp f 1 ((negEnd f).fn v₂) ((negEnd f).fn w) := by
    have hc := IsExp_conj f (negEnd f) 1 1 hf1 h3
    have heq : (truncAdExp f (negEnd f) 1 1).fn w = (negEnd f).fn w := by
      change V.add V.zero (V.smul (ratPow 1 0 * (fact 0 : Rat)⁻¹) ((negEnd f).fn w)) = (negEnd f).fn w
      have hcoef0 : ratPow 1 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      rw [hcoef0, V.zero_add, V.one_smul]
    rwa [heq] at hc
  exact ⟨mid.fn v₁, (negEnd f).fn v₂, h1', h2', h3'⟩

lemma part2_triple_f {V : QVec} (e f h : LinEnd V) (ht : IsSl2Triple e f h)
    {v w : V.Carrier} (hvw : IsWeyl e f v w) :
    IsWeyl e f (f.fn v) ((negEnd e).fn w) := by
  rcases ht with ⟨hhe, hhf, hef⟩
  obtain ⟨v₁, v₂, h1, h2, h3⟩ := hvw
  have hfh : ∀ u, (commEnd f h).fn u = (smulEnd 2 f).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hhf]; dsimp [smulEnd]; rw [← smul_neg_coeff]; norm_num
  have heh : ∀ u, (commEnd e h).fn u = (smulEnd (-2) e).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hhe]; dsimp [smulEnd]; rw [← smul_neg_coeff]
  have hfe : ∀ u, (commEnd f e).fn u = (negEnd h).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hef]
  have hf0 : ∀ u, (adOp f f 1).fn u = V.zero := fun u => commEnd_self f u
  have h1' : IsExp f 1 (f.fn v) (f.fn v₁) := by
    have hc := IsExp_conj f f 1 1 hf0 h1
    have heq : (truncAdExp f f 1 1).fn v₁ = f.fn v₁ := by
      change V.add V.zero (V.smul (ratPow 1 0 * (fact 0 : Rat)⁻¹) (f.fn v₁)) = f.fn v₁
      have hcoef0 : ratPow 1 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      rw [hcoef0, V.zero_add, V.one_smul]
    rwa [heq] at hc
  have hef' : ∀ u, (adOp e f 1).fn u = h.fn u := hef
  have hef2 : ∀ u, (adOp e f 2).fn u = (smulEnd (-2) e).fn u := fun u => by
    rw [adOp, commEnd_congr_right e _ _ hef', heh]
  have hef3 : ∀ u, (adOp e f 3).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right e _ _ hef2, commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  let mid : LinEnd V := addEnd (addEnd f (negEnd h)) (negEnd e)
  have h2' : IsExp e (-1) (f.fn v₁) (mid.fn v₂) := by
    have hc := IsExp_conj e f (-1) 3 hef3 h2
    have heq : (truncAdExp e f (-1) 3).fn v₂ = mid.fn v₂ := by
      change V.add (V.add (V.add V.zero (V.smul (ratPow (-1) 0 * (fact 0 : Rat)⁻¹) (f.fn v₂)))
          (V.smul (ratPow (-1) 1 * (fact 1 : Rat)⁻¹) ((adOp e f 1).fn v₂)))
          (V.smul (ratPow (-1) 2 * (fact 2 : Rat)⁻¹) ((adOp e f 2).fn v₂)) = mid.fn v₂
      rw [hef', hef2]
      simp only [addEnd, smulEnd, negEnd, mid]
      have hcoef0 : ratPow (-1) 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow (-1) 1 * (fact 1 : Rat)⁻¹ = -1 := by norm_num [ratPow, fact]
      have hcoef2 : ratPow (-1) 2 * (fact 2 : Rat)⁻¹ = (1 / 2 : Rat) := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, hcoef2, V.zero_add, V.one_smul, ← V.mul_smul]
      have hhalf : (1 / 2 : Rat) * (-2) = -1 := by norm_num
      rw [hhalf, smul_neg_coeff, smul_neg_coeff, V.one_smul, V.one_smul]
    rwa [heq] at hc
  have hmid1 : ∀ u, (commEnd f mid).fn u = (addEnd (smulEnd (-2) f) h).fn u := fun u => by
    simp only [mid]
    rw [commEnd_add_right, commEnd_add_right, commEnd_self, commEnd_neg_right,
      commEnd_neg_right]
    dsimp [negEnd]
    rw [hfh, hfe]
    dsimp [negEnd, smulEnd]
    rw [neg_neg, ← smul_neg_coeff, V.zero_add]
    rfl
  have hmid1' : ∀ u, (adOp f mid 1).fn u = (addEnd (smulEnd (-2) f) h).fn u := hmid1
  have hmid2 : ∀ u, (adOp f mid 2).fn u = (smulEnd 2 f).fn u := fun u => by
    rw [adOp, commEnd_congr_right f _ _ hmid1', commEnd_add_right,
      commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero, V.zero_add, hfh]
    rfl
  have hmid3 : ∀ u, (adOp f mid 3).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right f _ _ hmid2, commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  have h3' : IsExp f 1 (mid.fn v₂) ((negEnd e).fn w) := by
    have hc := IsExp_conj f mid 1 3 hmid3 h3
    have hmid_eq : (truncAdExp f mid 1 3).fn w = (negEnd e).fn w := by
      change V.add (V.add (V.add V.zero (V.smul (ratPow 1 0 * (fact 0 : Rat)⁻¹) (mid.fn w)))
          (V.smul (ratPow 1 1 * (fact 1 : Rat)⁻¹) ((adOp f mid 1).fn w)))
          (V.smul (ratPow 1 2 * (fact 2 : Rat)⁻¹) ((adOp f mid 2).fn w)) = (negEnd e).fn w
      rw [hmid1', hmid2]
      simp only [addEnd, smulEnd, negEnd, mid]
      have hcoef0 : ratPow 1 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow 1 1 * (fact 1 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef2 : ratPow 1 2 * (fact 2 : Rat)⁻¹ = (1 / 2 : Rat) := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, hcoef2, V.zero_add, V.one_smul, V.one_smul, ← V.mul_smul]
      have hhalf : (1 / 2 : Rat) * 2 = 1 := by norm_num
      rw [hhalf, V.one_smul, smul_neg_coeff]
      have h2f : V.smul 2 (f.fn w) = V.add (f.fn w) (f.fn w) := by
        have h11 : (2 : Rat) = 1 + 1 := by norm_num
        rw [h11, V.add_smul, V.one_smul]
      rw [h2f, neg_add]
      set fv := f.fn w
      set hv := h.fn w
      set ev := e.fn w
      calc V.add (V.add (V.add (V.add fv (V.neg hv)) (V.neg ev))
            (V.add (V.add (V.neg fv) (V.neg fv)) hv)) fv
          = V.add (V.add (V.add fv (V.neg hv)) (V.neg ev))
              (V.add (V.add (V.neg fv) (V.add (V.neg fv) hv)) fv) := by
            rw [V.add_assoc (V.neg fv) (V.neg fv) hv, V.add_assoc]
        _ = V.add (V.add (V.add fv (V.neg hv)) (V.neg ev))
              (V.add (V.neg fv) (V.add (V.add (V.neg fv) hv) fv)) := by
            rw [V.add_assoc (V.neg fv)]
        _ = V.add (V.add (V.add fv (V.neg hv)) (V.neg ev)) (V.add hv (V.neg fv)) := by
            rw [V.add_comm (V.neg fv) hv, V.add_assoc hv (V.neg fv) fv,
              V.add_left_neg, add_zero, V.add_comm (V.neg fv) hv]
        _ = V.add (V.add fv (V.neg hv)) (V.add (V.neg ev) (V.add hv (V.neg fv))) := by
            rw [V.add_assoc]
        _ = V.add (V.add (V.add fv (V.neg hv)) (V.add hv (V.neg fv))) (V.neg ev) := by
            rw [V.add_comm (V.neg ev), ← V.add_assoc]
        _ = V.add (V.add fv (V.add (V.neg hv) (V.add hv (V.neg fv)))) (V.neg ev) := by
            rw [V.add_assoc fv]
        _ = V.add (V.add fv (V.neg fv)) (V.neg ev) := by
            rw [← V.add_assoc (V.neg hv) hv (V.neg fv), V.add_left_neg, V.zero_add]
        _ = V.neg ev := by
            rw [add_right_neg, V.zero_add]
    rwa [hmid_eq] at hc
  exact ⟨f.fn v₁, mid.fn v₂, h1', h2', h3'⟩

lemma part2_triple_h {V : QVec} (e f h : LinEnd V) (ht : IsSl2Triple e f h)
    {v w : V.Carrier} (hvw : IsWeyl e f v w) :
    IsWeyl e f (h.fn v) ((negEnd h).fn w) := by
  rcases ht with ⟨hhe, hhf, hef⟩
  obtain ⟨v₁, v₂, h1, h2, h3⟩ := hvw
  have hfh : ∀ u, (commEnd f h).fn u = (smulEnd 2 f).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hhf]; dsimp [smulEnd]; rw [← smul_neg_coeff]; norm_num
  have heh : ∀ u, (commEnd e h).fn u = (smulEnd (-2) e).fn u := fun u => by
    rw [commEnd_antisymm]; dsimp [negEnd]; rw [hhe]; dsimp [smulEnd]; rw [← smul_neg_coeff]
  have hfh' : ∀ u, (adOp f h 1).fn u = (smulEnd 2 f).fn u := hfh
  have hfh2 : ∀ u, (adOp f h 2).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right f _ _ hfh', commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  let mid1 : LinEnd V := addEnd h (smulEnd 2 f)
  have h1' : IsExp f 1 (h.fn v) (mid1.fn v₁) := by
    have hc := IsExp_conj f h 1 2 hfh2 h1
    have hmeq : (truncAdExp f h 1 2).fn v₁ = mid1.fn v₁ := by
      change V.add (V.add V.zero (V.smul (ratPow 1 0 * (fact 0 : Rat)⁻¹) (h.fn v₁)))
          (V.smul (ratPow 1 1 * (fact 1 : Rat)⁻¹) ((commEnd f h).fn v₁)) = mid1.fn v₁
      rw [hfh]
      have hcoef0 : ratPow 1 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow 1 1 * (fact 1 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, V.zero_add, V.one_smul, V.one_smul]
      rfl
    rwa [hmeq] at hc
  have hm1_1 : ∀ u, (commEnd e mid1).fn u = (addEnd (smulEnd (-2) e) (smulEnd 2 h)).fn u :=
    fun u => by
      simp only [mid1]
      rw [commEnd_add_right, commEnd_smul_right, heh]
      dsimp [smulEnd]
      rw [hef]
      rfl
  have hm1_1' : ∀ u, (adOp e mid1 1).fn u = (addEnd (smulEnd (-2) e) (smulEnd 2 h)).fn u := hm1_1
  have hm1_2 : ∀ u, (adOp e mid1 2).fn u = (smulEnd (-4) e).fn u := fun u => by
    rw [adOp, commEnd_congr_right e _ _ hm1_1', commEnd_add_right,
      commEnd_smul_right, commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero, V.zero_add, heh, smulEnd, ← V.mul_smul]
    norm_num
  have hm1_3 : ∀ u, (adOp e mid1 3).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right e _ _ hm1_2, commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  let mid2 : LinEnd V := addEnd (negEnd h) (smulEnd 2 f)
  have h2' : IsExp e (-1) (mid1.fn v₁) (mid2.fn v₂) := by
    have hc := IsExp_conj e mid1 (-1) 3 hm1_3 h2
    have hmeq : (truncAdExp e mid1 (-1) 3).fn v₂ = mid2.fn v₂ := by
      change V.add (V.add (V.add V.zero (V.smul (ratPow (-1) 0 * (fact 0 : Rat)⁻¹) (mid1.fn v₂)))
          (V.smul (ratPow (-1) 1 * (fact 1 : Rat)⁻¹) ((adOp e mid1 1).fn v₂)))
          (V.smul (ratPow (-1) 2 * (fact 2 : Rat)⁻¹) ((adOp e mid1 2).fn v₂)) = mid2.fn v₂
      rw [hm1_1', hm1_2]
      simp only [addEnd, smulEnd, negEnd, mid1, mid2]
      have hcoef0 : ratPow (-1) 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow (-1) 1 * (fact 1 : Rat)⁻¹ = -1 := by norm_num [ratPow, fact]
      have hcoef2 : ratPow (-1) 2 * (fact 2 : Rat)⁻¹ = (1 / 2 : Rat) := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, hcoef2, V.zero_add, V.one_smul, ← V.mul_smul]
      have hhalf : (1 / 2 : Rat) * (-4) = -2 := by norm_num
      rw [hhalf, smul_neg_coeff, smul_neg_coeff, V.one_smul, neg_add, neg_neg]
      set hv := h.fn v₂
      set fv := f.fn v₂
      set ev := e.fn v₂
      have h2h : V.smul 2 hv = V.add hv hv := by
        have h11 : (2 : Rat) = 1 + 1 := by norm_num
        rw [h11, V.add_smul, V.one_smul]
      rw [h2h, neg_add]
      calc V.add (V.add (V.add hv (V.smul 2 fv)) (V.add (V.smul 2 ev) (V.add (V.neg hv) (V.neg hv))))
            (V.neg (V.smul 2 ev))
          = V.add (V.add hv (V.smul 2 fv))
              (V.add (V.add (V.smul 2 ev) (V.add (V.neg hv) (V.neg hv))) (V.neg (V.smul 2 ev))) := by
            rw [V.add_assoc]
        _ = V.add (V.add hv (V.smul 2 fv)) (V.add (V.neg hv) (V.neg hv)) := by
            rw [V.add_comm (V.smul 2 ev), V.add_assoc (V.add (V.neg hv) (V.neg hv)),
              add_right_neg, add_zero]
        _ = V.add (V.smul 2 fv) (V.add hv (V.add (V.neg hv) (V.neg hv))) := by
            rw [V.add_comm hv (V.smul 2 fv), V.add_assoc]
        _ = V.add (V.smul 2 fv) (V.neg hv) := by
            rw [← V.add_assoc hv, add_right_neg, V.zero_add]
        _ = V.add (V.neg hv) (V.smul 2 fv) := V.add_comm _ _
    rwa [hmeq] at hc
  have hm2_1 : ∀ u, (commEnd f mid2).fn u = (smulEnd (-2) f).fn u := fun u => by
    simp only [mid2]
    rw [commEnd_add_right, commEnd_neg_right, commEnd_smul_right]
    dsimp [smulEnd, negEnd]
    rw [commEnd_self, V.smul_zero, add_zero, hfh]
    dsimp [smulEnd]
    rw [← smul_neg_coeff]
  have hm2_1' : ∀ u, (adOp f mid2 1).fn u = (smulEnd (-2) f).fn u := hm2_1
  have hm2_2 : ∀ u, (adOp f mid2 2).fn u = V.zero := fun u => by
    rw [adOp, commEnd_congr_right f _ _ hm2_1', commEnd_smul_right]
    dsimp [smulEnd]
    rw [commEnd_self, V.smul_zero]
  have h3' : IsExp f 1 (mid2.fn v₂) ((negEnd h).fn w) := by
    have hc := IsExp_conj f mid2 1 2 hm2_2 h3
    have hmeq : (truncAdExp f mid2 1 2).fn w = (negEnd h).fn w := by
      change V.add (V.add V.zero (V.smul (ratPow 1 0 * (fact 0 : Rat)⁻¹) (mid2.fn w)))
          (V.smul (ratPow 1 1 * (fact 1 : Rat)⁻¹) ((adOp f mid2 1).fn w)) = (negEnd h).fn w
      rw [hm2_1']
      simp only [addEnd, smulEnd, negEnd, mid2]
      have hcoef0 : ratPow 1 0 * (fact 0 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      have hcoef1 : ratPow 1 1 * (fact 1 : Rat)⁻¹ = 1 := by norm_num [ratPow, fact]
      rw [hcoef0, hcoef1, V.zero_add, V.one_smul, V.one_smul, smul_neg_coeff, V.add_assoc,
        add_right_neg, add_zero]
    rwa [hmeq] at hc
  exact ⟨mid1.fn v₁, mid2.fn v₂, h1', h2', h3'⟩

lemma part2 :
    ∀ (V : QVec) (e f h : LinEnd V),
      IsSl2Triple e f h → IsLocNilp e → IsLocNilp f →
      (∀ v, ∃ w, IsWeyl e f v w) ∧
      (∀ v w, IsWeyl e f v w →
        IsWeyl e f (e.fn v) ((negEnd f).fn w) ∧
        IsWeyl e f (f.fn v) ((negEnd e).fn w) ∧
        IsWeyl e f (h.fn v) ((negEnd h).fn w)) := by
  intro V e f h ht he hf
  constructor
  · intro v
    obtain ⟨v₁, h1⟩ := part1_exist V f hf 1 v
    obtain ⟨v₂, h2⟩ := part1_exist V e he (-1) v₁
    obtain ⟨w, h3⟩ := part1_exist V f hf 1 v₂
    exact ⟨w, v₁, v₂, h1, h2, h3⟩
  · intro v w hvw
    exact ⟨part2_triple_e e f h ht hvw, part2_triple_f e f h ht hvw, part2_triple_h e f h ht hvw⟩

/-! Part (3): Kac-Moody intertwining and equivalence on real roots -/

lemma adOp_act_eq {K : KacMoodyData} {V : QVec} (ρ : QLieRep K.g V)
    (u a : K.g.vec.Carrier) (k : Nat) (v : V.Carrier) :
    (adOp (ρ.act u) (ρ.act a) k).fn v =
      (ρ.act (iterEnd (adEnd K.g u) k a)).fn v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [adOp, commEnd_congr_right (ρ.act u) _ _ ih, ← ρ.map_br, iterEnd, adEnd]

lemma truncAdExp_act_eq {K : KacMoodyData} {V : QVec} (ρ : QLieRep K.g V)
    (u a : K.g.vec.Carrier) (t : Rat) (m : Nat) (v : V.Carrier) :
    (truncAdExp (ρ.act u) (ρ.act a) t m).fn v =
      (ρ.act (truncExp (adEnd K.g u) t m a)).fn v := by
  induction m with
  | zero =>
    simp [truncAdExp, truncExp, zeroEnd, ρ.map_zero]
  | succ m ih =>
    rw [truncAdExp, truncExp, ρ.map_add]
    change V.add ((truncAdExp (ρ.act u) (ρ.act a) t m).fn v)
        (V.smul (ratPow t m * (fact m : Rat)⁻¹) ((adOp (ρ.act u) (ρ.act a) m).fn v)) =
      V.add ((ρ.act (truncExp (adEnd K.g u) t m a)).fn v)
        ((ρ.act (K.g.vec.smul (ratPow t m * (fact m : Rat)⁻¹) (iterEnd (adEnd K.g u) m a))).fn v)
    rw [ρ.map_smul, smulEnd, ih, adOp_act_eq]

lemma IsExp_intertwine {K : KacMoodyData} {V : QVec} (ρ : QLieRep K.g V)
    {u a b : K.g.vec.Carrier} {t : Rat}
    (hab : IsExp (adEnd K.g u) t a b)
    {v w : V.Carrier} (hvw : IsExp (ρ.act u) t v w) :
    IsExp (ρ.act u) t ((ρ.act a).fn v) ((ρ.act b).fn w) := by
  obtain ⟨M, hM, rfl⟩ := hab
  have hM0 : ∀ z, (adOp (ρ.act u) (ρ.act a) M).fn z = V.zero := fun z => by
    rw [adOp_act_eq, hM, ρ.map_zero]
  have hc := IsExp_conj (ρ.act u) (ρ.act a) t M hM0 hvw
  rwa [truncAdExp_act_eq] at hc

lemma IsWeyl_intertwine {K : KacMoodyData} {V : QVec} (ρ : QLieRep K.g V)
    {i : K.I} {a z : K.g.vec.Carrier}
    (haz : IsWeyl (adEnd K.g (K.e i)) (adEnd K.g (K.f i)) a z)
    {v w : V.Carrier} (hvw : IsWeyl (ρ.act (K.e i)) (ρ.act (K.f i)) v w) :
    IsWeyl (ρ.act (K.e i)) (ρ.act (K.f i)) ((ρ.act a).fn v) ((ρ.act z).fn w) := by
  obtain ⟨a₁, a₂, ha1, ha2, ha3⟩ := haz
  obtain ⟨v₁, v₂, hv1, hv2, hv3⟩ := hvw
  exact ⟨(ρ.act a₁).fn v₁, (ρ.act a₂).fn v₂,
    IsExp_intertwine ρ ha1 hv1,
    IsExp_intertwine ρ ha2 hv2,
    IsExp_intertwine ρ ha3 hv3⟩

lemma IsExp_zero_left {V : QVec} (x : LinEnd V) (t : Rat) :
    IsExp x t V.zero V.zero :=
  ⟨0, rfl, rfl⟩

lemma IsWeyl_zero_eq {V : QVec} (e f : LinEnd V) {u : V.Carrier}
    (h : IsWeyl e f V.zero u) : u = V.zero := by
  obtain ⟨v₁, v₂, h1, h2, h3⟩ := h
  have hv1 : v₁ = V.zero := part1_unique V f 1 V.zero v₁ V.zero h1 (IsExp_zero_left f 1)
  subst hv1
  have hv2 : v₂ = V.zero := part1_unique V e (-1) V.zero v₂ V.zero h2 (IsExp_zero_left e (-1))
  subst hv2
  exact part1_unique V f 1 V.zero u V.zero h3 (IsExp_zero_left f 1)

lemma IsExp_symm {V : QVec} (x : LinEnd V) (hx : IsLocNilp x) (t : Rat) {v w : V.Carrier}
    (hvw : IsExp x (-t) w v) : IsExp x t v w := by
  obtain ⟨w', hw'⟩ := part1_exist V x hx t v
  have h0 : IsExp x (t + -t) w w' := part1_comp V x t (-t) w v w' hvw hw'
  rw [add_neg_cancel] at h0
  have heq : w' = w := part1_unique V x 0 w w' w h0 (part1_zero V x hx w)
  rwa [← heq]

lemma IsWeyl_surj {V : QVec} (e f : LinEnd V) (he : IsLocNilp e) (hf : IsLocNilp f)
    (v : V.Carrier) : ∃ v₀, IsWeyl e f v₀ v := by
  obtain ⟨w₂, hw2⟩ := part1_exist V f hf (-1) v
  obtain ⟨w₁, hw1⟩ := part1_exist V e he 1 w₂
  obtain ⟨v₀, hv0⟩ := part1_exist V f hf (-1) w₁
  refine ⟨v₀, w₁, w₂, IsExp_symm f hf 1 hv0, ?_, IsExp_symm f hf 1 hw2⟩
  have h1' : IsExp e (-(-1)) w₂ w₁ := by simpa using hw1
  exact IsExp_symm e he (-1) h1'

lemma locNilp_step {K : KacMoodyData} {V : QVec} (ρ : QLieRep K.g V)
    (i : K.I) (he : IsLocNilp (ρ.act (K.e i))) (hf : IsLocNilp (ρ.act (K.f i)))
    {a z : K.g.vec.Carrier} (ha : IsLocNilp (ρ.act a))
    (haz : IsWeyl (adEnd K.g (K.e i)) (adEnd K.g (K.f i)) a z) :
    IsLocNilp (ρ.act z) := by
  intro v
  obtain ⟨v₀, hv₀⟩ := IsWeyl_surj (ρ.act (K.e i)) (ρ.act (K.f i)) he hf v
  have hiter : ∀ n, IsWeyl (ρ.act (K.e i)) (ρ.act (K.f i))
      (iterEnd (ρ.act a) n v₀) (iterEnd (ρ.act z) n v) := by
    intro n
    induction n with
    | zero => exact hv₀
    | succ n ih => exact IsWeyl_intertwine ρ haz ih
  obtain ⟨n, hn⟩ := ha v₀
  have hzn := hiter n
  rw [hn] at hzn
  exact ⟨n, IsWeyl_zero_eq _ _ hzn⟩

lemma locNilp_word {K : KacMoodyData} {V : QVec} (ρ : QLieRep K.g V)
    (hgen : ∀ i : K.I, IsLocNilp (ρ.act (K.e i)) ∧ IsLocNilp (ρ.act (K.f i)))
    (w : List K.I) :
    ∀ a x, IsLocNilp (ρ.act a) → IsWeylWordAct K w a x → IsLocNilp (ρ.act x) := by
  induction w with
  | nil =>
    intro a x ha hax
    rw [IsWeylWordAct] at hax
    rwa [hax]
  | cons i w ih =>
    intro a x ha hax
    obtain ⟨y, hay, hyx⟩ := hax
    exact locNilp_step ρ i (hgen i).1 (hgen i).2 (ih a y ha hay) hyx

lemma part3 :
    ∀ (K : KacMoodyData) (V : QVec) (ρ : QLieRep K.g V),
      (∀ i : K.I, IsLocNilp (ρ.act (K.e i)) ∧ IsLocNilp (ρ.act (K.f i))) ↔
      (∀ (w : List K.I) (j : K.I) (x y : K.g.vec.Carrier),
        IsWeylWordAct K w (K.e j) x → IsWeylWordAct K w (K.f j) y →
        IsLocNilp (ρ.act x) ∧ IsLocNilp (ρ.act y)) := by
  intro K V ρ
  constructor
  · intro hgen w j x y hx hy
    exact ⟨locNilp_word ρ hgen w (K.e j) x (hgen j).1 hx,
           locNilp_word ρ hgen w (K.f j) y (hgen j).2 hy⟩
  · intro hall i
    exact hall [] i (K.e i) (K.f i) rfl rfl

/-! Part (4): Concrete untwisted affine sl₂ loop representation -/

def loopVec : QVec where
  Carrier := Int → Rat × Rat
  zero := fun _ => (0, 0)
  add := fun u v k => ((u k).1 + (v k).1, (u k).2 + (v k).2)
  neg := fun u k => (-(u k).1, -(u k).2)
  smul := fun r u k => (r * (u k).1, r * (u k).2)
  add_assoc := fun a b c => by funext k; ext <;> dsimp <;> ring
  zero_add := fun a => by funext k; ext <;> dsimp <;> ring
  add_comm := fun a b => by funext k; ext <;> dsimp <;> ring
  add_left_neg := fun a => by funext k; ext <;> dsimp <;> ring
  smul_zero := fun r => by funext k; ext <;> dsimp <;> ring
  zero_smul := fun a => by funext k; ext <;> dsimp <;> ring
  one_smul := fun a => by funext k; ext <;> dsimp <;> ring
  smul_add := fun r a b => by funext k; ext <;> dsimp <;> ring
  add_smul := fun r s a => by funext k; ext <;> dsimp <;> ring
  mul_smul := fun r s a => by funext k; ext <;> dsimp <;> ring

def loopT : LinEnd loopVec where
  fn := fun v k => v (k - 1)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def loopE1 : LinEnd loopVec where
  fn := fun v k => ((v k).2, 0)
  map_zero := by funext k; ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; ext <;> simp [loopVec]
  map_smul := fun _ _ => by funext k; ext <;> simp [loopVec]

def loopF1 : LinEnd loopVec where
  fn := fun v k => (0, (v k).1)
  map_zero := by funext k; ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; ext <;> simp [loopVec]
  map_smul := fun _ _ => by funext k; ext <;> simp [loopVec]

def loopH1 : LinEnd loopVec where
  fn := fun v k => ((v k).1, -(v k).2)
  map_zero := by funext k; apply Prod.ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; apply Prod.ext; rfl; dsimp [loopVec]; ring
  map_smul := fun _ _ => by funext k; apply Prod.ext; rfl; dsimp [loopVec]; ring

def loopE0 : LinEnd loopVec where
  fn := fun v k => (0, (v (k - 1)).1)
  map_zero := by funext k; ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; ext <;> simp [loopVec]
  map_smul := fun _ _ => by funext k; ext <;> simp [loopVec]

def loopF0 : LinEnd loopVec where
  fn := fun v k => ((v (k + 1)).2, 0)
  map_zero := by funext k; ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; ext <;> simp [loopVec]
  map_smul := fun _ _ => by funext k; ext <;> simp [loopVec]

def loopH0 : LinEnd loopVec where
  fn := fun v k => (-(v k).1, (v k).2)
  map_zero := by funext k; apply Prod.ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; apply Prod.ext; dsimp [loopVec]; ring; rfl
  map_smul := fun _ _ => by funext k; apply Prod.ext; dsimp [loopVec]; ring; rfl

def loopEReal (n : Int) : LinEnd loopVec where
  fn := fun v k => ((v (k - n)).2, 0)
  map_zero := by funext k; ext <;> simp [loopVec]
  map_add := fun _ _ => by funext k; ext <;> simp [loopVec]
  map_smul := fun _ _ => by funext k; ext <;> simp [loopVec]

lemma part4 :
    ∃ (V : QVec) (e₀ f₀ h₀ e₁ f₁ h₁ T : LinEnd V) (eReal : Int → LinEnd V),
      IsSl2Triple e₀ f₀ h₀ ∧ IsSl2Triple e₁ f₁ h₁ ∧
      (∀ v, (commEnd h₁ e₀).fn v = (smulEnd (-2) e₀).fn v) ∧
      (∀ v, (commEnd h₀ e₁).fn v = (smulEnd (-2) e₁).fn v) ∧
      (∀ v, (commEnd e₁ f₀).fn v = V.zero) ∧
      (∀ v, (commEnd e₀ f₁).fn v = V.zero) ∧
      (∀ v, e₀.fn v = (compEnd T f₁).fn v) ∧
      (∀ v, (compEnd T f₀).fn v = e₁.fn v) ∧
      (∀ v, (commEnd T e₁).fn v = V.zero) ∧
      (∀ v, (eReal 0).fn v = e₁.fn v) ∧
      (∀ n v, (eReal (n + 1)).fn v = (compEnd T (eReal n)).fn v) ∧
      IsLocNilp e₀ ∧ IsLocNilp f₀ ∧ IsLocNilp e₁ ∧ IsLocNilp f₁ ∧
      ¬IsLocNilp h₀ ∧ ¬IsLocNilp h₁ ∧
      (∀ n : Int, IsLocNilp (eReal n) ∧ ∃ v, (eReal n).fn v ≠ V.zero) ∧
      (∃ v : V.Carrier, v ≠ V.zero ∧ ∀ n : Nat, iterEnd T n v ≠ V.zero) := by
  refine ⟨loopVec, loopE0, loopF0, loopH0, loopE1, loopF1, loopH1, loopT, loopEReal, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSl2Triple e₀ f₀ h₀
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, smulEnd, loopVec, loopH0, loopE0] <;> ring
    · funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, smulEnd, loopVec, loopH0, loopF0] <;> ring
    · funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, loopVec, loopE0, loopF0, loopH0]
      · have hk : k + 1 - 1 = k := add_sub_cancel_right k 1
        rw [hk]; ring
      · have hk : k - 1 + 1 = k := sub_add_cancel k 1
        rw [hk]; ring
  · -- IsSl2Triple e₁ f₁ h₁
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, smulEnd, loopVec, loopH1, loopE1] <;> ring
    · funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, smulEnd, loopVec, loopH1, loopF1] <;> ring
    · funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, loopVec, loopE1, loopF1, loopH1] <;> ring
  · -- [h₁, e₀] = -2 e₀
    intro v; funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, smulEnd, loopVec, loopH1, loopE0] <;> ring
  · -- [h₀, e₁] = -2 e₁
    intro v; funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, smulEnd, loopVec, loopH0, loopE1] <;> ring
  · -- [e₁, f₀] = 0
    intro v; funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, loopVec, loopE1, loopF0] <;> ring
  · -- [e₀, f₁] = 0
    intro v; funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, loopVec, loopE0, loopF1] <;> ring
  · -- e₀ = T ∘ f₁
    intro v; rfl
  · -- T ∘ f₀ = e₁
    intro v; funext k; ext <;> dsimp [compEnd, loopT, loopF0, loopE1]
    rw [sub_add_cancel]
  · -- [T, e₁] = 0
    intro v; funext k; ext <;> dsimp [commEnd, addEnd, negEnd, compEnd, loopVec, loopT, loopE1] <;> ring
  · -- eReal 0 = e₁
    intro v; funext k; apply Prod.ext <;> simp [loopEReal, loopE1]
  · -- eReal (n + 1) = T ∘ eReal n
    intro n v; funext k; ext <;> dsimp [compEnd, loopT, loopEReal]
    have hk : k - (n + 1) = k - 1 - n := by omega
    rw [hk]
  · -- IsLocNilp e₀
    intro v; refine ⟨2, ?_⟩; funext k; rfl
  · -- IsLocNilp f₀
    intro v; refine ⟨2, ?_⟩; funext k; rfl
  · -- IsLocNilp e₁
    intro v; refine ⟨2, ?_⟩; funext k; rfl
  · -- IsLocNilp f₁
    intro v; refine ⟨2, ?_⟩; funext k; rfl
  · -- ¬IsLocNilp h₀
    intro hh0
    let v0 : loopVec.Carrier := fun _ => (1, 0)
    have hval : ∀ n : Nat, (iterEnd loopH0 n v0 0).1 = 1 ∨ (iterEnd loopH0 n v0 0).1 = -1 := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        have hstep : ∀ u, (loopH0.fn u 0).1 = -(u 0).1 := fun _ => rfl
        rw [iterEnd, hstep]
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h]; norm_num
    obtain ⟨n, hn⟩ := hh0 v0
    have hz : (iterEnd loopH0 n v0 0).1 = 0 := by rw [hn]; rfl
    rcases hval n with h | h <;> linarith
  · -- ¬IsLocNilp h₁
    intro hh1
    let v0 : loopVec.Carrier := fun _ => (1, 0)
    have hval : ∀ n : Nat, iterEnd loopH1 n v0 = v0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterEnd, ih]
        funext k; simp [loopH1, v0]
    obtain ⟨n, hn⟩ := hh1 v0
    have hz : (iterEnd loopH1 n v0 0).1 = 0 := by rw [hn]; rfl
    rw [hval n] at hz
    norm_num [v0] at hz
  · -- ∀ n, IsLocNilp (eReal n) ∧ ∃ v, (eReal n).fn v ≠ 0
    intro n
    constructor
    · intro v; refine ⟨2, ?_⟩; funext k; rfl
    · refine ⟨fun _ => (0, 1), ?_⟩
      intro h0
      have hz : ((loopEReal n).fn (fun _ => (0, 1)) 0).1 = 0 := by
        rw [h0]; rfl
      norm_num [loopEReal] at hz
  · -- ∃ v ≠ 0, ∀ n, T^n v ≠ 0
    let v0 : loopVec.Carrier := fun k => if k = 0 then (1, 0) else (0, 0)
    refine ⟨v0, ?_, ?_⟩
    · intro h0
      have hz : (v0 0).1 = 0 := by rw [h0]; rfl
      norm_num [v0] at hz
    · intro n hn
      have hval : ∀ m k, iterEnd loopT m v0 k =
          if k = (m : Int) then (1, 0) else (0, 0) := by
        intro m
        induction m with
        | zero =>
          intro k
          simp [iterEnd, v0]
        | succ m ih =>
          intro k
          change iterEnd loopT m v0 (k - 1) = _
          rw [ih (k - 1)]
          have heq : (k - 1 = (m : Int)) ↔ (k = ((m + 1 : Nat) : Int)) := by omega
          simp [heq]
      have hz : (iterEnd loopT n v0 (n : Int)).1 = 0 := by rw [hn]; rfl
      rw [hval n (n : Int)] at hz
      norm_num at hz

end OMA.P_mo_333571

theorem OMA.solution : type_of% @OMA.S_mo_333571.main := by
  exact ⟨OMA.P_mo_333571.part1, OMA.P_mo_333571.part2,
         OMA.P_mo_333571.part3, OMA.P_mo_333571.part4⟩
