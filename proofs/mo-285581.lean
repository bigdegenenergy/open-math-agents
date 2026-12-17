import OMAStatements.S_mo_285581
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Lemmas

open OMA.S_mo_285581

namespace OMA.P_mo_285581

def sumQ : ℕ → (ℕ → ℚ) → ℚ := fun n f =>
  Nat.rec 0 (fun k acc => acc + f k) n

def prodQ : ℕ → (ℕ → ℚ) → ℚ := fun n f =>
  Nat.rec 1 (fun k acc => acc * f k) n

def iter : {α : Type} → ℕ → (α → α) → α → α := fun n f x =>
  Nat.rec x (fun _ acc => f acc) n

def X : (ℕ → ℚ) → (ℕ → ℚ) := fun F n =>
  match n with
  | 0 => 0
  | n + 1 => F n

def D : (ℕ → ℚ) → (ℕ → ℚ) := fun F n =>
  ((n + 1 : ℕ) : ℚ) * F (n + 1)

def weylAct : ℕ → (ℕ → ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ) := fun k P F n =>
  sumQ (k + 1) (fun i =>
    sumQ (k + 1 - i) (fun j =>
      P i j * (iter i X (iter j D F)) n))

def inBernstein : ℕ → (ℕ → ℕ → ℚ) → Prop := fun k P =>
  ∀ i j, k < i + j → P i j = 0

def isNonzeroOp : ℕ → (ℕ → ℕ → ℚ) → Prop := fun k P =>
  ∃ i j, i + j ≤ k ∧ P i j ≠ 0

def weylMul : ℕ → ℕ → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) :=
  fun a b P Q u v =>
    sumQ (a + 1) (fun i =>
      sumQ (a + 1 - i) (fun j =>
        sumQ (j + 1) (fun s =>
          if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s *
                Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j)
          else 0)))

def linDep : ℕ → (ℕ → ℕ → ℚ) → Prop := fun m v =>
  ∃ c : ℕ → ℚ, (∃ idx, idx < m ∧ c idx ≠ 0) ∧
    ∀ n : ℕ, sumQ m (fun idx => c idx * v idx n) = 0

def dimLe : ℕ → (ℕ → ℚ) → ℕ → Prop := fun k F B =>
  ∀ Ps : ℕ → ℕ → ℕ → ℚ, linDep (B + 1) (fun idx => weylAct k (Ps idx) F)

/-! ### Basic lemmas for `sumQ`, `prodQ`, `iter` -/

lemma sumQ_zero (f : ℕ → ℚ) : sumQ 0 f = 0 := rfl

lemma sumQ_succ (n : ℕ) (f : ℕ → ℚ) : sumQ (n + 1) f = sumQ n f + f n := rfl

lemma sumQ_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ k < n, f k = g k) :
    sumQ n f = sumQ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumQ_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

lemma sumQ_zero_fun (n : ℕ) (f : ℕ → ℚ) (h : ∀ k < n, f k = 0) : sumQ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumQ_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), add_zero]

lemma sumQ_add (n : ℕ) (f g : ℕ → ℚ) :
    sumQ n (fun k => f k + g k) = sumQ n f + sumQ n g := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih =>
    simp only [sumQ_succ, ih]
    ring

lemma sumQ_sub (n : ℕ) (f g : ℕ → ℚ) :
    sumQ n (fun k => f k - g k) = sumQ n f - sumQ n g := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih =>
    simp only [sumQ_succ, ih]
    ring

lemma sumQ_mul_left (c : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    sumQ n (fun k => c * f k) = c * sumQ n f := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih =>
    simp only [sumQ_succ, ih]
    ring

lemma sumQ_mul_right (c : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    sumQ n (fun k => f k * c) = sumQ n f * c := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih =>
    simp only [sumQ_succ, ih]
    ring

lemma sumQ_comm (m n : ℕ) (f : ℕ → ℕ → ℚ) :
    sumQ m (fun i => sumQ n (fun j => f i j)) =
      sumQ n (fun j => sumQ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumQ_zero]
    symm
    exact sumQ_zero_fun n _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumQ_succ, ih, ← sumQ_add]

lemma sumQ_single (n i : ℕ) (hi : i < n) (f : ℕ → ℚ)
    (h0 : ∀ k < n, k ≠ i → f k = 0) : sumQ n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumQ_succ]
    by_cases hni : n = i
    · subst hni
      rw [sumQ_zero_fun n f (fun k hk => h0 k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)), zero_add]
    · have hi' : i < n := by omega
      rw [ih hi' (fun k hk hki => h0 k (Nat.lt_succ_of_lt hk) hki),
        h0 n (Nat.lt_succ_self n) hni, add_zero]

lemma sumQ_shift_add (a b : ℕ) (f : ℕ → ℚ) :
    sumQ (a + b) f = sumQ a f + sumQ b (fun k => f (a + k)) := by
  induction b with
  | zero => simp [sumQ_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, sumQ_succ, ih, sumQ_succ]
    ring

lemma sumQ_drop_left (a b : ℕ) (f : ℕ → ℚ) (h : ∀ k < a, f k = 0) :
    sumQ (a + b) f = sumQ b (fun k => f (a + k)) := by
  rw [sumQ_shift_add, sumQ_zero_fun a f h, zero_add]

lemma sumQ_drop_left_le {a m : ℕ} (ham : a ≤ m) (f : ℕ → ℚ) (h : ∀ k < a, f k = 0) :
    sumQ m f = sumQ (m - a) (fun k => f (a + k)) := by
  have hm : m = a + (m - a) := (Nat.add_sub_cancel' ham).symm
  conv_lhs => rw [hm]
  exact sumQ_drop_left a (m - a) f h

lemma sumQ_trunc_le {a m : ℕ} (ham : a ≤ m) (f : ℕ → ℚ)
    (h : ∀ k, a ≤ k → k < m → f k = 0) :
    sumQ m f = sumQ a f := by
  have hm : m = a + (m - a) := (Nat.add_sub_cancel' ham).symm
  conv_lhs => rw [hm]
  rw [sumQ_shift_add]
  have hz : sumQ (m - a) (fun k => f (a + k)) = 0 :=
    sumQ_zero_fun (m - a) _ (fun k hk => h (a + k) (Nat.le_add_right a k) (by omega))
  rw [hz, add_zero]

lemma sumQ_succ_shift (n : ℕ) (f : ℕ → ℚ) :
    sumQ (n + 1) f = f 0 + sumQ n (fun k => f (k + 1)) := by
  have h := sumQ_shift_add 1 n f
  rw [Nat.add_comm 1 n] at h
  rw [h]
  simp only [sumQ_succ, sumQ_zero, zero_add]
  congr 1
  exact sumQ_congr (fun k _ => by rw [Nat.add_comm 1 k])

lemma sumQ_remove : ∀ (n i₀ : ℕ), i₀ < n + 1 → ∀ (f : ℕ → ℚ),
    sumQ (n + 1) f = f i₀ + sumQ n (fun i => f (if i < i₀ then i else i + 1))
  | 0, i₀, hi, f => by
    have : i₀ = 0 := by omega
    subst this
    simp [sumQ_succ, sumQ_zero]
  | n + 1, i₀, hi, f => by
    by_cases hlast : i₀ = n + 1
    · subst hlast
      rw [sumQ_succ]
      have hcon : sumQ (n + 1) (fun i => f (if i < n + 1 then i else i + 1)) = sumQ (n + 1) f :=
        sumQ_congr (fun i hi' => by rw [if_pos hi'])
      rw [hcon]
      ring
    · have hi' : i₀ < n + 1 := by omega
      rw [sumQ_succ, sumQ_remove n i₀ hi' f]
      have hrhs : sumQ (n + 1) (fun i => f (if i < i₀ then i else i + 1)) =
          sumQ n (fun i => f (if i < i₀ then i else i + 1)) + f (n + 1) := by
        rw [sumQ_succ, if_neg (by omega)]
      rw [hrhs]
      ring

lemma iter_zero {α : Type} (f : α → α) (x : α) : iter 0 f x = x := rfl

lemma iter_succ {α : Type} (n : ℕ) (f : α → α) (x : α) :
    iter (n + 1) f x = f (iter n f x) := rfl

lemma iter_add {α : Type} (a b : ℕ) (f : α → α) (x : α) :
    iter (a + b) f x = iter a f (iter b f x) := by
  induction a with
  | zero => simp [iter_zero]
  | succ a ih =>
    rw [Nat.succ_add, iter_succ, ih, iter_succ]

/-! ### `X`, `D`, linearity, and Weyl commutation -/

lemma X_add (F G : ℕ → ℚ) (n : ℕ) : X (fun m => F m + G m) n = X F n + X G n := by
  cases n <;> simp [X]

lemma X_smul (c : ℚ) (F : ℕ → ℚ) (n : ℕ) : X (fun m => c * F m) n = c * X F n := by
  cases n <;> simp [X]

lemma X_zero_fun (n : ℕ) : X (fun _ => 0) n = 0 := by
  cases n <;> rfl

lemma D_add (F G : ℕ → ℚ) (n : ℕ) : D (fun m => F m + G m) n = D F n + D G n := by
  simp only [D]; ring

lemma D_smul (c : ℚ) (F : ℕ → ℚ) (n : ℕ) : D (fun m => c * F m) n = c * D F n := by
  simp only [D]; ring

lemma D_zero_fun (n : ℕ) : D (fun _ => 0) n = 0 := by
  simp [D]

lemma iter_X_zero (i n : ℕ) : iter i X (fun _ => 0) n = 0 := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ]
    cases n with
    | zero => rfl
    | succ m => exact ih m

lemma iter_X_add (i : ℕ) (F G : ℕ → ℚ) (n : ℕ) :
    iter i X (fun m => F m + G m) n = iter i X F n + iter i X G n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, iter_succ, iter_succ]
    cases n with
    | zero => simp [X]
    | succ m => exact ih m

lemma iter_X_smul (i : ℕ) (c : ℚ) (F : ℕ → ℚ) (n : ℕ) :
    iter i X (fun m => c * F m) n = c * iter i X F n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, iter_succ]
    cases n with
    | zero => simp [X]
    | succ m => exact ih m

lemma iter_X_sumQ (i N : ℕ) (F : ℕ → ℕ → ℚ) (n : ℕ) :
    iter i X (fun m => sumQ N (fun k => F k m)) n =
      sumQ N (fun k => iter i X (F k) n) := by
  induction N with
  | zero => exact iter_X_zero i n
  | succ N ih =>
    simp only [sumQ_succ]
    rw [iter_X_add, ih]

lemma iter_D_zero (j n : ℕ) : iter j D (fun _ => 0) n = 0 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [iter_succ]
    simp only [D, ih (n + 1), mul_zero]

lemma iter_D_add (j : ℕ) (F G : ℕ → ℚ) (n : ℕ) :
    iter j D (fun m => F m + G m) n = iter j D F n + iter j D G n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [iter_succ, iter_succ, iter_succ]
    simp only [D, ih (n + 1)]
    ring

lemma iter_D_smul (j : ℕ) (c : ℚ) (F : ℕ → ℚ) (n : ℕ) :
    iter j D (fun m => c * F m) n = c * iter j D F n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [iter_succ, iter_succ]
    simp only [D, ih (n + 1)]
    ring

lemma iter_D_sumQ (j N : ℕ) (F : ℕ → ℕ → ℚ) (n : ℕ) :
    iter j D (fun m => sumQ N (fun k => F k m)) n =
      sumQ N (fun k => iter j D (F k) n) := by
  induction N with
  | zero => exact iter_D_zero j n
  | succ N ih =>
    simp only [sumQ_succ]
    rw [iter_D_add, ih]

lemma iter_X_eq (i : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    iter i X F n = if i ≤ n then F (n - i) else 0 := by
  induction i generalizing n with
  | zero => simp [iter_zero]
  | succ i ih =>
    rw [iter_succ]
    cases n with
    | zero => simp [X]
    | succ m =>
      simp only [X, ih m]
      by_cases h : i ≤ m
      · have h' : i + 1 ≤ m + 1 := by omega
        rw [if_pos h, if_pos h', Nat.succ_sub_succ]
      · have h' : ¬ (i + 1 ≤ m + 1) := by omega
        rw [if_neg h, if_neg h']

lemma D_X_comm (F : ℕ → ℚ) (n : ℕ) : D (X F) n - X (D F) n = F n := by
  cases n with
  | zero => simp [D, X]
  | succ m =>
    simp only [D, X]
    push_cast
    ring

lemma D_iter_X (p : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    D (iter p X F) n = iter p X (D F) n + (p : ℚ) * iter (p - 1) X F n := by
  induction p generalizing n with
  | zero => simp [iter_zero]
  | succ p ih =>
    have hcomm := D_X_comm (iter p X F) n
    have h1 : D (iter (p + 1) X F) n = X (D (iter p X F)) n + iter p X F n := by
      rw [iter_succ]
      linarith
    rw [h1]
    have h2 : X (D (iter p X F)) n =
        X (fun m => iter p X (D F) m + (p : ℚ) * iter (p - 1) X F m) n := by
      cases n with
      | zero => rfl
      | succ m => exact ih m
    rw [h2, X_add, X_smul]
    rw [← iter_succ p X (D F)]
    cases p with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      norm_num
    | succ p' =>
      have hp : p' + 1 - 1 = p' := by omega
      rw [hp, ← iter_succ p' X F]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

lemma iter_D_iter_X (j p : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    iter j D (iter p X F) n =
      sumQ (j + 1) (fun s =>
        if s ≤ p then
          ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
            iter (p - s) X (iter (j - s) D F) n
        else 0) := by
  induction j generalizing n with
  | zero =>
    simp only [iter_zero, sumQ_succ, sumQ_zero, zero_add, Nat.zero_le, if_true,
      Nat.factorial_zero, Nat.choose_zero_right, mul_one, Nat.cast_one, one_mul, Nat.sub_zero]
  | succ j ih =>
    rw [iter_succ]
    have hD : D (iter j D (iter p X F)) n =
        D (fun m => sumQ (j + 1) (fun s =>
          if s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              iter (p - s) X (iter (j - s) D F) m
          else 0)) n := by
      simp only [D]
      rw [ih (n + 1)]
    rw [hD]
    have hDsum : ∀ (N : ℕ) (g : ℕ → ℕ → ℚ),
        D (fun m => sumQ N (fun s => g s m)) n = sumQ N (fun s => D (g s) n) := by
      intro N g
      induction N with
      | zero => exact D_zero_fun n
      | succ N ihN => simp only [sumQ_succ, D_add, ihN]
    rw [hDsum]
    have hterm : ∀ s < j + 1,
        D (fun m => if s ≤ p then
          ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
            iter (p - s) X (iter (j - s) D F) m
          else 0) n =
        (if s ≤ p then
          ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
            iter (p - s) X (iter (j + 1 - s) D F) n
          else 0) +
        (if s < p then
          ((Nat.factorial (s + 1) * Nat.choose j s * Nat.choose p (s + 1) : ℕ) : ℚ) *
            iter (p - (s + 1)) X (iter (j + 1 - (s + 1)) D F) n
          else 0) := by
      intro s hs
      by_cases hsp : s ≤ p
      · have hcon : D (fun m => if s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              iter (p - s) X (iter (j - s) D F) m
            else 0) n =
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              D (iter (p - s) X (iter (j - s) D F)) n := by
          simp only [if_pos hsp, D_smul]
        rw [hcon, D_iter_X]
        have hjs : D (iter (j - s) D F) = iter (j + 1 - s) D F := by
          have : j + 1 - s = (j - s) + 1 := by omega
          rw [this, iter_succ]
        rw [hjs]
        by_cases hslt : s < p
        · have hps : p - s - 1 = p - (s + 1) := by omega
          have hjs2 : j - s = j + 1 - (s + 1) := by omega
          rw [if_pos hsp, if_pos hslt, hps, hjs2]
          have hch : Nat.choose p (s + 1) * (s + 1) = Nat.choose p s * (p - s) :=
            Nat.choose_succ_right_eq p s
          have hfac : Nat.factorial (s + 1) = (s + 1) * Nat.factorial s :=
            Nat.factorial_succ s
          have hnat : Nat.factorial s * Nat.choose j s * Nat.choose p s * (p - s) =
              Nat.factorial (s + 1) * Nat.choose j s * Nat.choose p (s + 1) := by
            calc Nat.factorial s * Nat.choose j s * Nat.choose p s * (p - s)
                = Nat.factorial s * Nat.choose j s * (Nat.choose p s * (p - s)) := by ring
              _ = Nat.factorial s * Nat.choose j s * (Nat.choose p (s + 1) * (s + 1)) := by rw [hch]
              _ = ((s + 1) * Nat.factorial s) * Nat.choose j s * Nat.choose p (s + 1) := by ring
              _ = Nat.factorial (s + 1) * Nat.choose j s * Nat.choose p (s + 1) := by rw [hfac]
          have hq : ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) * ((p - s : ℕ) : ℚ) =
              ((Nat.factorial (s + 1) * Nat.choose j s * Nat.choose p (s + 1) : ℕ) : ℚ) := by
            exact_mod_cast hnat
          rw [mul_add]
          congr 1
          calc ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                (((p - s : ℕ) : ℚ) * iter (p - (s + 1)) X (iter (j + 1 - (s + 1)) D F) n)
              = (((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) * ((p - s : ℕ) : ℚ)) *
                  iter (p - (s + 1)) X (iter (j + 1 - (s + 1)) D F) n := by ring
            _ = ((Nat.factorial (s + 1) * Nat.choose j s * Nat.choose p (s + 1) : ℕ) : ℚ) *
                  iter (p - (s + 1)) X (iter (j + 1 - (s + 1)) D F) n := by rw [hq]
        · have heq : p = s := by omega
          subst heq
          simp only [if_pos (le_refl p), if_neg hslt, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      · have hslt : ¬ (s < p) := by omega
        simp only [if_neg hsp, if_neg hslt, D_zero_fun, add_zero]
    rw [sumQ_congr hterm, sumQ_add]
    let A : ℕ → ℚ := fun s =>
      if s ≤ p then
        ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
          iter (p - s) X (iter (j + 1 - s) D F) n
      else 0
    let B : ℕ → ℚ := fun s =>
      if s < p then
        ((Nat.factorial (s + 1) * Nat.choose j s * Nat.choose p (s + 1) : ℕ) : ℚ) *
          iter (p - (s + 1)) X (iter (j + 1 - (s + 1)) D F) n
      else 0
    have hA : sumQ (j + 1) A = sumQ (j + 2) (fun s => if s ≤ j then A s else 0) := by
      symm
      rw [sumQ_succ, if_neg (by omega), add_zero]
      exact sumQ_congr (fun s hs => by rw [if_pos (by omega)])
    have hB : sumQ (j + 1) B = sumQ (j + 2) (fun s => if 0 < s then B (s - 1) else 0) := by
      symm
      rw [sumQ_succ_shift, if_neg (by omega), zero_add]
      exact sumQ_congr (fun s _ => by rw [if_pos (by omega), Nat.add_sub_cancel])
    change sumQ (j + 1) A + sumQ (j + 1) B = _
    rw [hA, hB, ← sumQ_add]
    refine sumQ_congr (fun s hs => ?_)
    cases s with
    | zero =>
      simp only [Nat.zero_le, if_true, Nat.lt_irrefl, if_false, add_zero, A]
      by_cases h0p : 0 ≤ p
      · simp [if_pos h0p]
      · simp [if_neg h0p]
    | succ s' =>
      by_cases hsp : s' + 1 ≤ p
      · have hs'lt : s' < p := by omega
        by_cases hs'j : s' + 1 ≤ j
        · simp only [A, B, if_pos hs'j, if_pos hsp, if_pos (Nat.zero_lt_succ s'),
            Nat.add_sub_cancel, if_pos hs'lt]
          have hch : Nat.choose (j + 1) (s' + 1) = Nat.choose j s' + Nat.choose j (s' + 1) :=
            Nat.choose_succ_succ' j s'
          have hnat : Nat.factorial (s' + 1) * Nat.choose j (s' + 1) * Nat.choose p (s' + 1) +
              Nat.factorial (s' + 1) * Nat.choose j s' * Nat.choose p (s' + 1) =
              Nat.factorial (s' + 1) * Nat.choose (j + 1) (s' + 1) * Nat.choose p (s' + 1) := by
            rw [hch]; ring
          have hq : ((Nat.factorial (s' + 1) * Nat.choose j (s' + 1) * Nat.choose p (s' + 1) : ℕ) : ℚ) +
              ((Nat.factorial (s' + 1) * Nat.choose j s' * Nat.choose p (s' + 1) : ℕ) : ℚ) =
              ((Nat.factorial (s' + 1) * Nat.choose (j + 1) (s' + 1) * Nat.choose p (s' + 1) : ℕ) : ℚ) := by
            exact_mod_cast hnat
          rw [← add_mul, hq]
        · have hs'j : s' = j := by omega
          rw [hs'j] at hsp hs'lt ⊢
          simp only [A, B, if_neg (by omega : ¬ (j + 1 ≤ j)), zero_add,
            if_pos (Nat.zero_lt_succ j), Nat.add_sub_cancel, if_pos hs'lt,
            if_pos hsp, Nat.choose_self j, Nat.choose_self (j + 1)]
      · have hs'lt : ¬ (s' < p) := by omega
        simp only [A, B, if_neg hsp, if_pos (Nat.zero_lt_succ s'), Nat.add_sub_cancel,
          if_neg hs'lt, ite_self, zero_add]

/-! ### Part 1: Weyl algebra properties -/

lemma part1_inBernstein (a b : ℕ) (P Q : ℕ → ℕ → ℚ) :
    inBernstein (a + b) (weylMul a b P Q) := by
  intro u v huv
  refine sumQ_zero_fun (a + 1) _ (fun i hi => ?_)
  refine sumQ_zero_fun (a + 1 - i) _ (fun j hj => ?_)
  refine sumQ_zero_fun (j + 1) _ (fun s hs => ?_)
  split_ifs with h
  · exfalso; omega
  · rfl

lemma sumTri_eq_square (k : ℕ) (f : ℕ → ℕ → ℚ) :
    sumQ (k + 1) (fun i => sumQ (k + 1 - i) (fun j => f i j)) =
      sumQ (k + 1) (fun i => sumQ (k + 1) (fun j => if i + j ≤ k then f i j else 0)) := by
  refine sumQ_congr (fun i hi => ?_)
  have hik : k + 1 - i ≤ k + 1 := by omega
  symm
  rw [sumQ_trunc_le hik _ (fun j hj1 hj2 => by rw [if_neg (by omega)])]
  exact sumQ_congr (fun j hj => by rw [if_pos (by omega)])

lemma weylAct_eq_square (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct k P F n =
      sumQ (k + 1) (fun i => sumQ (k + 1) (fun j =>
        if i + j ≤ k then P i j * iter i X (iter j D F) n else 0)) :=
  sumTri_eq_square k (fun i j => P i j * iter i X (iter j D F) n)

lemma weylMul_eq_cube (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (u v : ℕ) :
    weylMul a b P Q u v =
      sumQ (a + 1) (fun i => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
        if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
          ((Nat.factorial s * Nat.choose j s *
              Nat.choose (u + s - i) s : ℕ) : ℚ) *
            P i j * Q (u + s - i) (v + s - j)
        else 0))) := by
  refine sumQ_congr (fun i hi => ?_)
  symm
  rw [sumQ_trunc_le (by omega : a + 1 - i ≤ a + 1) _ (fun j hj1 hj2 => by
    exact sumQ_zero_fun (a + 1) _ (fun s _ => by rw [if_neg (by omega)]))]
  refine sumQ_congr (fun j hj => ?_)
  symm
  rw [sumQ_trunc_le (by omega : j + 1 ≤ a + 1) _ (fun s hs1 hs2 => by
    rw [if_neg (by omega)])]
  refine sumQ_congr (fun s hs => ?_)
  by_cases hc : i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b
  · rw [if_pos (by omega : i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b), if_pos hc]
  · rw [if_neg (by tauto : ¬ (i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b)), if_neg hc]

lemma part1_weylAct_mul (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct (a + b) (weylMul a b P Q) F n = weylAct a P (weylAct b Q F) n := by
  have hrhs1 : weylAct a P (weylAct b Q F) n =
      sumQ (a + 1) (fun i => sumQ (a + 1) (fun j =>
        if i + j ≤ a then
          P i j * iter i X (iter j D (weylAct b Q F)) n
        else 0)) := weylAct_eq_square a P (weylAct b Q F) n
  have hrhs_term : ∀ i j, i + j ≤ a →
      P i j * iter i X (iter j D (weylAct b Q F)) n =
      sumQ (a + 1) (fun s => sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
        if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
          ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
            P i j * Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
        else 0))) := by
    intro i j hij
    have hact : weylAct b Q F = fun m =>
        sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
          if p + q ≤ b then Q p q * iter p X (iter q D F) m else 0)) := by
      funext m
      exact weylAct_eq_square b Q F m
    rw [hact]
    have hD2 : ∀ p,
        iter j D (fun m => sumQ (b + 1) (fun q =>
          if p + q ≤ b then Q p q * iter p X (iter q D F) m else 0)) =
        fun m => sumQ (b + 1) (fun q =>
          iter j D (fun m' => if p + q ≤ b then Q p q * iter p X (iter q D F) m' else 0) m) := by
      intro p
      funext m
      exact iter_D_sumQ j (b + 1) _ m
    have hD1 : iter j D (fun m => sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
          if p + q ≤ b then Q p q * iter p X (iter q D F) m else 0))) =
        fun m => sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
          iter j D (fun m' => if p + q ≤ b then Q p q * iter p X (iter q D F) m' else 0) m)) := by
      funext m
      rw [iter_D_sumQ]
      exact sumQ_congr (fun p _ => by rw [hD2 p])
    rw [hD1, iter_X_sumQ]
    have hX1 : ∀ p, iter i X (fun m => sumQ (b + 1) (fun q =>
          iter j D (fun m' => if p + q ≤ b then Q p q * iter p X (iter q D F) m' else 0) m)) n =
        sumQ (b + 1) (fun q => iter i X (fun m =>
          iter j D (fun m' => if p + q ≤ b then Q p q * iter p X (iter q D F) m' else 0) m) n) := by
      intro p
      exact iter_X_sumQ i (b + 1) _ n
    rw [sumQ_congr (fun p _ => hX1 p)]
    have hinner : sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
        iter i X (fun m => iter j D (fun m' =>
          if p + q ≤ b then Q p q * iter p X (iter q D F) m' else 0) m) n)) =
        sumQ (b + 1) (fun p => sumQ (b + 1) (fun q => sumQ (a + 1) (fun s =>
          if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
          else 0))) := by
      refine sumQ_congr (fun p hp => sumQ_congr (fun q hq => ?_))
      by_cases hpq : p + q ≤ b
      · simp only [if_pos hpq]
        have hsm : (fun m => iter j D (fun m' => Q p q * iter p X (iter q D F) m') m) =
            (fun m => Q p q * iter j D (iter p X (iter q D F)) m) := by
          funext m; exact iter_D_smul j (Q p q) _ m
        rw [hsm, iter_X_smul]
        have hcomm : iter i X (iter j D (iter p X (iter q D F))) n =
            sumQ (j + 1) (fun s =>
              if s ≤ p then
                ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                  iter (i + p - s) X (iter (j - s + q) D F) n
              else 0) := by
          have h1 : iter j D (iter p X (iter q D F)) = fun m => sumQ (j + 1) (fun s =>
              if s ≤ p then
                ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                  iter (p - s) X (iter (j - s) D (iter q D F)) m
              else 0) := by
            funext m; exact iter_D_iter_X j p (iter q D F) m
          rw [h1, iter_X_sumQ]
          refine sumQ_congr (fun s hs => ?_)
          by_cases hsp : s ≤ p
          · simp only [if_pos hsp, iter_X_smul]
            congr 1
            rw [← iter_add, ← iter_add]
            have hps : i + (p - s) = i + p - s := by omega
            rw [hps]
          · simp only [if_neg hsp, iter_X_zero]
        rw [hcomm]
        have htrunc : sumQ (j + 1) (fun s =>
            if s ≤ p then
              ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                iter (i + p - s) X (iter (j - s + q) D F) n
            else 0) =
            sumQ (a + 1) (fun s =>
              if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
                ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                  iter (i + p - s) X (iter (j - s + q) D F) n
              else 0) := by
          symm
          rw [sumQ_trunc_le (by omega : j + 1 ≤ a + 1) _ (fun s hs1 _ => by rw [if_neg (by omega)])]
          exact sumQ_congr (fun s hs => by
            have hsj : s ≤ j := by omega
            by_cases hsp : s ≤ p
            · rw [if_pos ⟨hpq, hsj, hsp⟩, if_pos hsp]
            · rw [if_neg (by tauto), if_neg hsp])
        rw [htrunc, ← sumQ_mul_left]
        refine sumQ_congr (fun s _ => ?_)
        split_ifs <;> ring
      · simp only [if_neg hpq, iter_D_zero, iter_X_zero]
        symm
        exact sumQ_zero_fun (a + 1) _ (fun s _ => by rw [if_neg (by omega)])
    rw [hinner, ← sumQ_mul_left]
    have hmul : sumQ (b + 1) (fun p => P i j * sumQ (b + 1) (fun q => sumQ (a + 1) (fun s =>
        if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
          ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
            Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
        else 0))) =
        sumQ (b + 1) (fun p => sumQ (b + 1) (fun q => sumQ (a + 1) (fun s =>
          if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              P i j * Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
          else 0))) := by
      refine sumQ_congr (fun p _ => ?_)
      rw [← sumQ_mul_left]
      refine sumQ_congr (fun q _ => ?_)
      rw [← sumQ_mul_left]
      refine sumQ_congr (fun s _ => ?_)
      split_ifs <;> ring
    rw [hmul]
    have hqs : ∀ p, sumQ (b + 1) (fun q => sumQ (a + 1) (fun s =>
        if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
          ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
            P i j * Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
        else 0)) =
        sumQ (a + 1) (fun s => sumQ (b + 1) (fun q =>
          if p + q ≤ b ∧ s ≤ j ∧ s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              P i j * Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
          else 0)) := fun p => sumQ_comm (b + 1) (a + 1) _
    simp_rw [hqs]
    exact sumQ_comm (b + 1) (a + 1) _
  have hrhs2 : weylAct a P (weylAct b Q F) n =
      sumQ (a + 1) (fun i => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
        if i + j ≤ a ∧ s ≤ j then
          sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
            if p + q ≤ b ∧ s ≤ p then
              ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                P i j * Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
            else 0))
        else 0))) := by
    rw [hrhs1]
    refine sumQ_congr (fun i _ => sumQ_congr (fun j _ => ?_))
    by_cases hij : i + j ≤ a
    · rw [if_pos hij, hrhs_term i j hij]
      refine sumQ_congr (fun s _ => ?_)
      by_cases hsj : s ≤ j
      · rw [if_pos ⟨hij, hsj⟩]
        refine sumQ_congr (fun p _ => sumQ_congr (fun q _ => ?_))
        by_cases hcond : p + q ≤ b ∧ s ≤ p
        · rw [if_pos ⟨hcond.1, hsj, hcond.2⟩, if_pos hcond]
        · rw [if_neg (by tauto), if_neg hcond]
      · rw [if_neg (by tauto)]
        exact sumQ_zero_fun (b + 1) _ (fun p _ => sumQ_zero_fun (b + 1) _ (fun q _ =>
          by rw [if_neg (by tauto)]))
    · rw [if_neg hij]
      symm
      exact sumQ_zero_fun (a + 1) _ (fun s _ => by rw [if_neg (by tauto)])
  have hlhs1 : weylAct (a + b) (weylMul a b P Q) F n =
      sumQ (a + b + 1) (fun u => sumQ (a + b + 1) (fun v =>
        sumQ (a + 1) (fun i => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
          if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
          else 0))))) := by
    rw [weylAct_eq_square]
    refine sumQ_congr (fun u _ => sumQ_congr (fun v _ => ?_))
    by_cases huv : u + v ≤ a + b
    · rw [if_pos huv, weylMul_eq_cube, ← sumQ_mul_right]
      refine sumQ_congr (fun i _ => ?_)
      rw [← sumQ_mul_right]
      refine sumQ_congr (fun j _ => ?_)
      rw [← sumQ_mul_right]
      refine sumQ_congr (fun s _ => ?_)
      by_cases h1 : i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b
      · rw [if_pos h1, if_pos ⟨huv, h1⟩]
      · rw [if_neg h1, if_neg (by tauto), zero_mul]
    · rw [if_neg huv]
      symm
      exact sumQ_zero_fun (a + 1) _ (fun i _ => sumQ_zero_fun (a + 1) _ (fun j _ =>
        sumQ_zero_fun (a + 1) _ (fun s _ => by rw [if_neg (by tauto)])))
  have hlhs2 : weylAct (a + b) (weylMul a b P Q) F n =
      sumQ (a + 1) (fun i => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
        if i + j ≤ a ∧ s ≤ j then
          sumQ (a + b + 1) (fun u => sumQ (a + b + 1) (fun v =>
            if u + v ≤ a + b ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
              ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
            else 0))
        else 0))) := by
    rw [hlhs1]
    have hvi : ∀ u, sumQ (a + b + 1) (fun v => sumQ (a + 1) (fun i =>
        sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
          if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
          else 0)))) =
        sumQ (a + 1) (fun i => sumQ (a + b + 1) (fun v =>
          sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
            if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
              ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
            else 0)))) := fun u => sumQ_comm (a + b + 1) (a + 1) _
    simp_rw [hvi]
    rw [sumQ_comm (a + b + 1) (a + 1)]
    have hsw1 : ∀ i, sumQ (a + b + 1) (fun u => sumQ (a + b + 1) (fun v =>
        sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
          if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
          else 0)))) =
        sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
          sumQ (a + b + 1) (fun u => sumQ (a + b + 1) (fun v =>
            if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
              ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
            else 0)))) := by
      intro i
      have h1 : ∀ u, sumQ (a + b + 1) (fun v => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
          if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
          else 0))) =
          sumQ (a + 1) (fun j => sumQ (a + b + 1) (fun v => sumQ (a + 1) (fun s =>
            if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
              ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
            else 0))) := fun u => sumQ_comm (a + b + 1) (a + 1) _
      simp_rw [h1]
      rw [sumQ_comm (a + b + 1) (a + 1)]
      refine sumQ_congr (fun j _ => ?_)
      have h2 : ∀ u, sumQ (a + b + 1) (fun v => sumQ (a + 1) (fun s =>
          if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
          else 0)) =
          sumQ (a + 1) (fun s => sumQ (a + b + 1) (fun v =>
            if u + v ≤ a + b ∧ i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
              ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
            else 0)) := fun u => sumQ_comm (a + b + 1) (a + 1) _
      simp_rw [h2]
      exact sumQ_comm (a + b + 1) (a + 1) _
    simp_rw [hsw1]
    refine sumQ_congr (fun i _ => sumQ_congr (fun j _ => sumQ_congr (fun s _ => ?_)))
    by_cases hijs : i + j ≤ a ∧ s ≤ j
    · rw [if_pos hijs]
      refine sumQ_congr (fun u _ => sumQ_congr (fun v _ => ?_))
      by_cases hcond : u + v ≤ a + b ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b
      · rw [if_pos ⟨hcond.1, hijs.1, hijs.2, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩, if_pos hcond]
      · rw [if_neg (by tauto), if_neg hcond]
    · rw [if_neg hijs]
      exact sumQ_zero_fun (a + b + 1) _ (fun u _ => sumQ_zero_fun (a + b + 1) _ (fun v _ =>
        by rw [if_neg (by tauto)]))
  rw [hlhs2, hrhs2]
  refine sumQ_congr (fun i hi => sumQ_congr (fun j hj => sumQ_congr (fun s hs => ?_)))
  by_cases hijs : i + j ≤ a ∧ s ≤ j
  · simp only [if_pos hijs]
    by_cases hsb : s ≤ b
    · have hi_le : i ≤ a + b + 1 := by omega
      rw [sumQ_drop_left_le hi_le _ (fun u hu => sumQ_zero_fun (a + b + 1) _ (fun v _ =>
        by rw [if_neg (by omega)]))]
      have htrunc_u : b + 1 - s ≤ a + b + 1 - i := by omega
      rw [sumQ_trunc_le htrunc_u _ (fun u' hu'1 hu'2 => sumQ_zero_fun (a + b + 1) _ (fun v _ =>
        by rw [if_neg (by omega)]))]
      symm
      have hs_le : s ≤ b + 1 := by omega
      rw [sumQ_drop_left_le hs_le _ (fun p hp => sumQ_zero_fun (b + 1) _ (fun q _ =>
        by rw [if_neg (by omega)]))]
      refine sumQ_congr (fun u' hu' => ?_)
      symm
      have hjs_le : j - s ≤ a + b + 1 := by omega
      rw [sumQ_drop_left_le hjs_le _ (fun v hv => by rw [if_neg (by omega)])]
      have htrunc_v : b + 1 ≤ a + b + 1 - (j - s) := by omega
      rw [sumQ_trunc_le htrunc_v _ (fun q hq1 hq2 => by rw [if_neg (by omega)])]
      refine sumQ_congr (fun q hq => ?_)
      have h1 : i + u' + s - i = s + u' := by omega
      have h2 : j - s + q + s - j = q := by omega
      have h3 : i + (s + u') - s = i + u' := by omega
      have h4 : j - s + q = (j - s) + q := rfl
      by_cases hcond : (s + u') + q ≤ b
      · have hL : (i + u') + (j - s + q) ≤ a + b ∧ i ≤ i + u' ∧ j ≤ (j - s + q) + s ∧
            (i + u' + s - i) + (j - s + q + s - j) ≤ b := by omega
        have hR : (s + u') + q ≤ b ∧ s ≤ s + u' := by omega
        rw [if_pos hL, if_pos hR, h1, h2, h3]
      · have hL : ¬ ((i + u') + (j - s + q) ≤ a + b ∧ i ≤ i + u' ∧ j ≤ (j - s + q) + s ∧
            (i + u' + s - i) + (j - s + q + s - j) ≤ b) := by omega
        have hR : ¬ ((s + u') + q ≤ b ∧ s ≤ s + u') := by omega
        rw [if_neg hL, if_neg hR]
    · have hL : sumQ (a + b + 1) (fun u => sumQ (a + b + 1) (fun v =>
          if u + v ≤ a + b ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
          else 0)) = 0 :=
        sumQ_zero_fun (a + b + 1) _ (fun u _ => sumQ_zero_fun (a + b + 1) _ (fun v _ =>
          by rw [if_neg (by omega)]))
      have hR : sumQ (b + 1) (fun p => sumQ (b + 1) (fun q =>
          if p + q ≤ b ∧ s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              P i j * Q p q * iter (i + p - s) X (iter (j - s + q) D F) n
          else 0)) = 0 :=
        sumQ_zero_fun (b + 1) _ (fun p _ => sumQ_zero_fun (b + 1) _ (fun q _ =>
          by rw [if_neg (by omega)]))
      rw [hL, hR]
  · simp only [if_neg hijs]

lemma maxWeightSupport_aux (k : ℕ) (P : ℕ → ℕ → ℚ) :
    ∀ M : ℕ,
      (∀ i j, i + j ≤ k → P i j ≠ 0 → (i + j) * (k + 1) + i ≤ M) →
      (∃ i j, i + j ≤ k ∧ P i j ≠ 0) →
      ∃ i₁ j₁, i₁ + j₁ ≤ k ∧ P i₁ j₁ ≠ 0 ∧
        ∀ i j, i + j ≤ k → P i j ≠ 0 → (i + j) * (k + 1) + i ≤ (i₁ + j₁) * (k + 1) + i₁
  | 0, hbound, ⟨i₀, j₀, h0, hp0⟩ =>
    ⟨i₀, j₀, h0, hp0, fun i j hij hp => by
      have hb1 := hbound i j hij hp
      omega⟩
  | M + 1, hbound, hex => by
    by_cases htop : ∃ i₁ j₁, i₁ + j₁ ≤ k ∧ P i₁ j₁ ≠ 0 ∧ (i₁ + j₁) * (k + 1) + i₁ = M + 1
    · rcases htop with ⟨i₁, j₁, h1, hp1, heq⟩
      exact ⟨i₁, j₁, h1, hp1, fun i j hij hp => by
        rw [heq]; exact hbound i j hij hp⟩
    · apply maxWeightSupport_aux k P M
      · intro i j hij hp
        have hb := hbound i j hij hp
        have hne : (i + j) * (k + 1) + i ≠ M + 1 := fun h => htop ⟨i, j, hij, hp, h⟩
        omega
      · exact hex

lemma maxWeightSupport (k : ℕ) (P : ℕ → ℕ → ℚ) (hP : isNonzeroOp k P) :
    ∃ i₁ j₁, i₁ + j₁ ≤ k ∧ P i₁ j₁ ≠ 0 ∧
      (∀ i j, i + j ≤ k → P i j ≠ 0 → i + j ≤ i₁ + j₁) ∧
      (∀ i j, i + j = i₁ + j₁ → P i j ≠ 0 → i ≤ i₁) := by
  have hbound : ∀ i j, i + j ≤ k → P i j ≠ 0 → (i + j) * (k + 1) + i ≤ k * (k + 1) + k := by
    intro i j hij _
    have hi : i ≤ k := by omega
    nlinarith
  rcases maxWeightSupport_aux k P (k * (k + 1) + k) hbound hP with
    ⟨i₁, j₁, h1, hp1, hmax⟩
  refine ⟨i₁, j₁, h1, hp1, ?_, ?_⟩
  · intro i j hij hp
    have hm := hmax i j hij hp
    by_contra hlt
    have hlt' : i₁ + j₁ < i + j := by omega
    have hi1 : i₁ ≤ k := by omega
    nlinarith
  · intro i j heq hp
    have hij : i + j ≤ k := by omega
    have hm := hmax i j hij hp
    rw [heq] at hm
    omega

lemma part1_isNonzeroOp_mul (a b : ℕ) (P Q : ℕ → ℕ → ℚ)
    (hP : isNonzeroOp a P) (hQ : isNonzeroOp b Q) :
    isNonzeroOp (a + b) (weylMul a b P Q) := by
  rcases maxWeightSupport a P hP with ⟨i₁, j₁, hij1, hP1, hmaxW1, hmaxI1⟩
  rcases maxWeightSupport b Q hQ with ⟨p₂, q₂, hpq2, hQ2, hmaxW2, hmaxI2⟩
  have huniq : ∀ i j s, i + j ≤ a → s ≤ j →
      i ≤ i₁ + p₂ → j ≤ j₁ + q₂ + s →
      (i₁ + p₂ + s - i) + (j₁ + q₂ + s - j) ≤ b →
      P i j ≠ 0 → Q (i₁ + p₂ + s - i) (j₁ + q₂ + s - j) ≠ 0 →
      i = i₁ ∧ j = j₁ ∧ s = 0 := by
    intro i j s hij hsj hiu hjvs hqb hPi hQq
    have hw1 : i + j ≤ i₁ + j₁ := hmaxW1 i j hij hPi
    have hw2 : (i₁ + p₂ + s - i) + (j₁ + q₂ + s - j) ≤ p₂ + q₂ :=
      hmaxW2 _ _ hqb hQq
    have hs0 : s = 0 := by omega
    subst hs0
    have hw1eq : i + j = i₁ + j₁ := by omega
    have hw2eq : (i₁ + p₂ + 0 - i) + (j₁ + q₂ + 0 - j) = p₂ + q₂ := by omega
    have hi_le : i ≤ i₁ := hmaxI1 i j hw1eq hPi
    have hp_le : i₁ + p₂ + 0 - i ≤ p₂ := hmaxI2 _ _ hw2eq hQq
    have hi_eq : i = i₁ := by omega
    have hj_eq : j = j₁ := by omega
    exact ⟨hi_eq, hj_eq, rfl⟩
  have hterm_zero : ∀ i j s, i + j ≤ a → s ≤ j → (i ≠ i₁ ∨ j ≠ j₁ ∨ s ≠ 0) →
      (if i ≤ i₁ + p₂ ∧ j ≤ j₁ + q₂ + s ∧ (i₁ + p₂ + s - i) + (j₁ + q₂ + s - j) ≤ b then
        ((Nat.factorial s * Nat.choose j s *
            Nat.choose (i₁ + p₂ + s - i) s : ℕ) : ℚ) *
          P i j * Q (i₁ + p₂ + s - i) (j₁ + q₂ + s - j)
      else 0) = 0 := by
    intro i j s hij hsj hne
    split_ifs with hc
    · by_cases hPi : P i j = 0
      · simp [hPi]
      · by_cases hQq : Q (i₁ + p₂ + s - i) (j₁ + q₂ + s - j) = 0
        · simp [hQq]
        · exfalso
          have hu := huniq i j s hij hsj hc.1 hc.2.1 hc.2.2 hPi hQq
          rcases hne with h | h | h
          · exact h hu.1
          · exact h hu.2.1
          · exact h hu.2.2
    · rfl
  refine ⟨i₁ + p₂, j₁ + q₂, by omega, ?_⟩
  have hcalc : weylMul a b P Q (i₁ + p₂) (j₁ + q₂) = P i₁ j₁ * Q p₂ q₂ := by
    unfold weylMul
    rw [sumQ_single (a + 1) i₁ (by omega) _ (fun i hi hne => ?_)]
    · rw [sumQ_single (a + 1 - i₁) j₁ (by omega) _ (fun j hj hne => ?_)]
      · rw [sumQ_single (j₁ + 1) 0 (by omega) _ (fun s hs hne => ?_)]
        · have hcond : i₁ ≤ i₁ + p₂ ∧ j₁ ≤ j₁ + q₂ + 0 ∧
              (i₁ + p₂ + 0 - i₁) + (j₁ + q₂ + 0 - j₁) ≤ b := by omega
          rw [if_pos hcond]
          have hu : i₁ + p₂ + 0 - i₁ = p₂ := by omega
          have hv : j₁ + q₂ + 0 - j₁ = q₂ := by omega
          rw [hu, hv, Nat.factorial_zero, Nat.choose_zero_right, Nat.choose_zero_right]
          norm_num
        · exact hterm_zero i₁ j₁ s (by omega) (by omega) (Or.inr (Or.inr hne))
      · refine sumQ_zero_fun (j + 1) _ (fun s hs => ?_)
        exact hterm_zero i₁ j s (by omega) (by omega) (Or.inr (Or.inl hne))
    · refine sumQ_zero_fun (a + 1 - i) _ (fun j hj => ?_)
      refine sumQ_zero_fun (j + 1) _ (fun s hs => ?_)
      exact hterm_zero i j s (by omega) (by omega) (Or.inl hne)
  rw [hcalc]
  exact mul_ne_zero hP1 hQ2

/-! ### Part 2: Bernstein inequality and D-finite ↔ Holonomic equivalence -/

lemma part2_bernstein_lower (F : ℕ → ℚ) (hF : ∃ n, F n ≠ 0) (k : ℕ) :
    ¬ linDep (k + 1) (fun idx => iter idx X F) := by
  classical
  rintro ⟨c, ⟨idx_w, hidx_w, hc_w⟩, hsum⟩
  let n₀ := Nat.find hF
  have hn₀ : F n₀ ≠ 0 := Nat.find_spec hF
  have hn₀_min : ∀ m < n₀, F m = 0 := by
    intro m hm
    by_contra h
    exact Nat.find_min hF hm h
  have hex_c : ∃ idx, idx < k + 1 ∧ c idx ≠ 0 := ⟨idx_w, hidx_w, hc_w⟩
  let idx₀ := Nat.find hex_c
  have hidx₀ : idx₀ < k + 1 ∧ c idx₀ ≠ 0 := Nat.find_spec hex_c
  have hidx₀_min : ∀ idx < idx₀, c idx = 0 := by
    intro idx hlt
    by_contra h
    exact Nat.find_min hex_c hlt ⟨by omega, h⟩
  have hval := hsum (n₀ + idx₀)
  have hsingle : sumQ (k + 1) (fun idx => c idx * iter idx X F (n₀ + idx₀)) = c idx₀ * F n₀ := by
    rw [sumQ_single (k + 1) idx₀ hidx₀.1 _ (fun idx hidx hne => ?_)]
    · rw [iter_X_eq, if_pos (by omega)]
      have hsub : n₀ + idx₀ - idx₀ = n₀ := by omega
      rw [hsub]
    · by_cases hlt : idx < idx₀
      · rw [hidx₀_min idx hlt, zero_mul]
      · have hgt : idx₀ < idx := by omega
        rw [iter_X_eq]
        split_ifs with hle
        · have hlt2 : n₀ + idx₀ - idx < n₀ := by omega
          rw [hn₀_min _ hlt2, mul_zero]
        · rw [mul_zero]
  rw [hsingle] at hval
  exact mul_ne_zero hidx₀.2 hn₀ hval

lemma linDep_of_gt : ∀ (N M : ℕ), N < M → ∀ (v : ℕ → ℕ → ℚ),
    ∃ c : ℕ → ℚ, (∃ idx, idx < M ∧ c idx ≠ 0) ∧
      ∀ j < N, sumQ M (fun idx => c idx * v idx j) = 0
  | 0, M, hNM, _ =>
    ⟨fun idx => if idx = 0 then 1 else 0,
      ⟨0, hNM, by norm_num⟩,
      fun j hj => by omega⟩
  | N + 1, M, hNM, v => by
    classical
    by_cases hall : ∀ idx < M, v idx N = 0
    · rcases linDep_of_gt N M (by omega) v with ⟨c, ⟨idx, hidx, hc⟩, hsum⟩
      refine ⟨c, ⟨idx, hidx, hc⟩, fun j hj => ?_⟩
      by_cases hjN : j = N
      · subst hjN
        exact sumQ_zero_fun M _ (fun i hi => by rw [hall i hi, mul_zero])
      · exact hsum j (by omega)
    · push_neg at hall
      rcases hall with ⟨i₀, hi₀M, hv0⟩
      let M' := M - 1
      have hMM' : M = M' + 1 := by omega
      have hNM' : N < M' := by omega
      let reidx : ℕ → ℕ := fun i => if i < i₀ then i else i + 1
      let w : ℕ → ℕ → ℚ := fun i j => v (reidx i) j - (v (reidx i) N / v i₀ N) * v i₀ j
      rcases linDep_of_gt N M' hNM' w with ⟨d, ⟨iw, hiwM', hdw⟩, hsum_w⟩
      let c : ℕ → ℚ := fun idx =>
        if idx = i₀ then - sumQ M' (fun i => d i * (v (reidx i) N / v i₀ N))
        else if idx < i₀ then d idx
        else d (idx - 1)
      have hcreidx : ∀ i, c (reidx i) = d i := by
        intro i
        by_cases hii : i < i₀
        · simp only [reidx, if_pos hii, c, if_neg (by omega : i ≠ i₀), if_pos hii]
        · simp only [reidx, if_neg hii, c, if_neg (by omega : i + 1 ≠ i₀),
            if_neg (by omega : ¬ (i + 1 < i₀)), Nat.add_sub_cancel]
      refine ⟨c, ?_, ?_⟩
      · refine ⟨reidx iw, ?_, ?_⟩
        · simp only [reidx]
          split_ifs <;> omega
        · rw [hcreidx]; exact hdw
      · intro j hj
        rw [hMM', sumQ_remove M' i₀ (by omega) (fun idx => c idx * v idx j)]
        have hrem : sumQ M' (fun i => c (reidx i) * v (reidx i) j) =
            sumQ M' (fun i => d i * v (reidx i) j) :=
          sumQ_congr (fun i _ => by rw [hcreidx i])
        rw [hrem]
        by_cases hjN : j = N
        · rw [hjN]
          have hci₀ : c i₀ * v i₀ N = - sumQ M' (fun i => d i * v (reidx i) N) := by
            simp only [c, if_pos rfl]
            rw [neg_mul, ← sumQ_mul_right]
            congr 1
            refine sumQ_congr (fun i _ => ?_)
            rw [mul_assoc, div_mul_cancel₀ _ hv0]
          rw [hci₀, neg_add_cancel]
        · have hhj : j < N := by omega
          have h0 := hsum_w j hhj
          have hw_expand : sumQ M' (fun i => d i * w i j) =
              sumQ M' (fun i => d i * v (reidx i) j) +
                (- sumQ M' (fun i => d i * (v (reidx i) N / v i₀ N))) * v i₀ j := by
            have hw1 : (fun i => d i * w i j) =
                (fun i => d i * v (reidx i) j - d i * (v (reidx i) N / v i₀ N) * v i₀ j) := by
              funext i
              simp only [w]
              ring
            rw [hw1, sumQ_sub, neg_mul, ← sumQ_mul_right]
            ring
          rw [h0] at hw_expand
          have hci₀ : c i₀ * v i₀ j =
              (- sumQ M' (fun i => d i * (v (reidx i) N / v i₀ N))) * v i₀ j := by
            simp only [c, if_pos rfl]
          rw [hci₀]
          linarith

def triEnc (i j : ℕ) : ℕ := ((i + j) * (i + j + 1)) / 2 + i

def triNext : ℕ × ℕ → ℕ × ℕ
  | (i, 0) => (0, i + 1)
  | (i, j + 1) => (i + 1, j)

def triDec (n : ℕ) : ℕ × ℕ := iter n triNext (0, 0)

def triCount (k : ℕ) : ℕ := ((k + 1) * (k + 2)) / 2

lemma mul_succ_div_two (m : ℕ) : ((m + 1) * (m + 2)) / 2 = (m * (m + 1)) / 2 + m + 1 := by
  have hev : ∃ q, m * (m + 1) = 2 * q := by
    by_cases hm : m % 2 = 0
    · have hm2 : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
      exact ⟨(m / 2) * (m + 1), by nlinarith⟩
    · have hm1 : (m + 1) % 2 = 0 := by omega
      have hm2 : 2 * ((m + 1) / 2) + (m + 1) % 2 = m + 1 := Nat.div_add_mod (m + 1) 2
      exact ⟨m * ((m + 1) / 2), by nlinarith⟩
  rcases hev with ⟨q, hq⟩
  have h1 : (m + 1) * (m + 2) = 2 * (q + m + 1) := by nlinarith
  rw [hq, h1, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

lemma triEnc_triNext (p : ℕ × ℕ) : triEnc (triNext p).1 (triNext p).2 = triEnc p.1 p.2 + 1 := by
  rcases p with ⟨i, j⟩
  cases j with
  | zero =>
    simp only [triNext, triEnc, Nat.zero_add, Nat.add_zero]
    rw [mul_succ_div_two i]
  | succ j =>
    simp only [triNext, triEnc]
    have hsum : i + 1 + j = i + (j + 1) := by omega
    rw [hsum]
    omega

lemma triEnc_triDec (n : ℕ) : triEnc (triDec n).1 (triDec n).2 = n := by
  induction n with
  | zero => simp [triDec, iter_zero, triEnc]
  | succ n ih =>
    simp only [triDec, iter_succ] at ih ⊢
    rw [triEnc_triNext, ih]

lemma triEnc_lt_triCount (i j k : ℕ) (h : i + j ≤ k) : triEnc i j < triCount k := by
  have h1 : triEnc i j < triCount (i + j) := by
    simp only [triEnc, triCount]
    rw [mul_succ_div_two (i + j)]
    omega
  have h2 : triCount (i + j) ≤ triCount k := by
    simp only [triCount]
    exact Nat.div_le_div_right (by nlinarith)
  omega

lemma triEnc_inj {i₁ j₁ i₂ j₂ : ℕ} (h : triEnc i₁ j₁ = triEnc i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hw : i₁ + j₁ = i₂ + j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : triEnc i₁ j₁ < triCount (i₁ + j₁) := triEnc_lt_triCount i₁ j₁ (i₁ + j₁) (le_refl _)
      have h2 : triCount (i₁ + j₁) ≤ ((i₂ + j₂) * (i₂ + j₂ + 1)) / 2 := by
        simp only [triCount]
        exact Nat.div_le_div_right (by nlinarith)
      have h3 : ((i₂ + j₂) * (i₂ + j₂ + 1)) / 2 ≤ triEnc i₂ j₂ := by
        simp only [triEnc]; omega
      omega
    · have h1 : triEnc i₂ j₂ < triCount (i₂ + j₂) := triEnc_lt_triCount i₂ j₂ (i₂ + j₂) (le_refl _)
      have h2 : triCount (i₂ + j₂) ≤ ((i₁ + j₁) * (i₁ + j₁ + 1)) / 2 := by
        simp only [triCount]
        exact Nat.div_le_div_right (by nlinarith)
      have h3 : ((i₁ + j₁) * (i₁ + j₁ + 1)) / 2 ≤ triEnc i₁ j₁ := by
        simp only [triEnc]; omega
      omega
  have hi : i₁ = i₂ := by
    simp only [triEnc, hw] at h
    omega
  exact ⟨hi, by omega⟩

lemma triDec_triEnc (i j : ℕ) : triDec (triEnc i j) = (i, j) := by
  have h := triEnc_inj (triEnc_triDec (triEnc i j))
  exact Prod.ext h.1 h.2

lemma triDec_sum_le {n k : ℕ} (hn : n < triCount k) : (triDec n).1 + (triDec n).2 ≤ k := by
  by_contra hlt
  have hge : k + 1 ≤ (triDec n).1 + (triDec n).2 := by omega
  have h1 : triCount k ≤ (((triDec n).1 + (triDec n).2) * ((triDec n).1 + (triDec n).2 + 1)) / 2 := by
    simp only [triCount]
    exact Nat.div_le_div_right (by nlinarith)
  have h2 : (((triDec n).1 + (triDec n).2) * ((triDec n).1 + (triDec n).2 + 1)) / 2 ≤
      triEnc (triDec n).1 (triDec n).2 := by
    simp only [triEnc]; omega
  rw [triEnc_triDec] at h2
  omega

lemma triDec_inj {m n : ℕ} (h : triDec m = triDec n) : m = n := by
  have h1 := triEnc_triDec m
  have h2 := triEnc_triDec n
  rw [h] at h1
  omega

lemma weylAct_sumQ_op (k M : ℕ) (c : ℕ → ℚ) (Ps : ℕ → ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct k (fun i j => sumQ M (fun idx => c idx * Ps idx i j)) F n =
      sumQ M (fun idx => c idx * weylAct k (Ps idx) F n) := by
  simp only [weylAct_eq_square]
  have h1 : sumQ (k + 1) (fun i => sumQ (k + 1) (fun j =>
      if i + j ≤ k then sumQ M (fun idx => c idx * Ps idx i j) * iter i X (iter j D F) n else 0)) =
      sumQ (k + 1) (fun i => sumQ (k + 1) (fun j =>
        sumQ M (fun idx => c idx * (if i + j ≤ k then Ps idx i j * iter i X (iter j D F) n else 0)))) := by
    refine sumQ_congr (fun i _ => sumQ_congr (fun j _ => ?_))
    by_cases hij : i + j ≤ k
    · simp only [if_pos hij]
      rw [← sumQ_mul_right]
      refine sumQ_congr (fun idx _ => by ring)
    · simp only [if_neg hij, mul_zero]
      symm
      exact sumQ_zero_fun M _ (fun _ _ => by ring)
  rw [h1]
  have hsw : ∀ i, sumQ (k + 1) (fun j => sumQ M (fun idx =>
      c idx * (if i + j ≤ k then Ps idx i j * iter i X (iter j D F) n else 0))) =
      sumQ M (fun idx => sumQ (k + 1) (fun j =>
        c idx * (if i + j ≤ k then Ps idx i j * iter i X (iter j D F) n else 0))) :=
    fun i => sumQ_comm (k + 1) M _
  simp_rw [hsw]
  rw [sumQ_comm (k + 1) M]
  refine sumQ_congr (fun idx _ => ?_)
  symm
  rw [← sumQ_mul_left]
  refine sumQ_congr (fun i _ => ?_)
  rw [← sumQ_mul_left]

lemma weylMul_sumQ_left (a b M : ℕ) (c : ℕ → ℚ) (Rs : ℕ → ℕ → ℕ → ℚ) (P : ℕ → ℕ → ℚ) (u v : ℕ) :
    weylMul a b (fun i j => sumQ M (fun idx => c idx * Rs idx i j)) P u v =
      sumQ M (fun idx => c idx * weylMul a b (Rs idx) P u v) := by
  simp only [weylMul_eq_cube]
  have h1 : sumQ (a + 1) (fun i => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
      if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
        ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
          sumQ M (fun idx => c idx * Rs idx i j) * P (u + s - i) (v + s - j)
      else 0))) =
      sumQ (a + 1) (fun i => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s =>
        sumQ M (fun idx => c idx *
          (if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
              Rs idx i j * P (u + s - i) (v + s - j)
          else 0))))) := by
    refine sumQ_congr (fun i _ => sumQ_congr (fun j _ => sumQ_congr (fun s _ => ?_)))
    split_ifs with hc
    · rw [← sumQ_mul_left, ← sumQ_mul_right]
      refine sumQ_congr (fun idx _ => by ring)
    · symm; exact sumQ_zero_fun M _ (fun _ _ => by ring)
  rw [h1]
  have hsw1 : ∀ i j, sumQ (a + 1) (fun s => sumQ M (fun idx => c idx *
      (if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
        ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
          Rs idx i j * P (u + s - i) (v + s - j)
      else 0))) =
      sumQ M (fun idx => sumQ (a + 1) (fun s => c idx *
        (if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
          ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
            Rs idx i j * P (u + s - i) (v + s - j)
        else 0))) := fun i j => sumQ_comm (a + 1) M _
  simp_rw [hsw1]
  have hsw2 : ∀ i, sumQ (a + 1) (fun j => sumQ M (fun idx => sumQ (a + 1) (fun s => c idx *
      (if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
        ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
          Rs idx i j * P (u + s - i) (v + s - j)
      else 0)))) =
      sumQ M (fun idx => sumQ (a + 1) (fun j => sumQ (a + 1) (fun s => c idx *
        (if i + j ≤ a ∧ s ≤ j ∧ i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
          ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
            Rs idx i j * P (u + s - i) (v + s - j)
        else 0)))) := fun i => sumQ_comm (a + 1) M _
  simp_rw [hsw2]
  rw [sumQ_comm (a + 1) M]
  refine sumQ_congr (fun idx _ => ?_)
  symm
  rw [← sumQ_mul_left]
  refine sumQ_congr (fun i _ => ?_)
  rw [← sumQ_mul_left]
  refine sumQ_congr (fun j _ => ?_)
  rw [← sumQ_mul_left]

lemma weylAct_congr_op (k : ℕ) (P Q : ℕ → ℕ → ℚ) (F : ℕ → ℚ)
    (h : ∀ i j, i + j ≤ k → P i j = Q i j) (n : ℕ) :
    weylAct k P F n = weylAct k Q F n := by
  simp only [weylAct_eq_square]
  refine sumQ_congr (fun i _ => sumQ_congr (fun j _ => ?_))
  split_ifs with hij
  · rw [h i j hij]
  · rfl

lemma part2_dim_bound (F : ℕ → ℚ) (e : ℕ) (he : 1 ≤ e) (P : ℕ → ℕ → ℚ)
    (hPnz : isNonzeroOp e P) (hPann : ∀ n, weylAct e P F n = 0)
    (k : ℕ) (hk : e ≤ k) :
    dimLe k F (((k + 1) * (k + 2)) / 2 - ((k - e + 1) * (k - e + 2)) / 2) := by
  intro Ps
  let D_dim := triCount k
  let K_dim := triCount (k - e)
  have hKD : K_dim ≤ D_dim := by
    simp only [K_dim, D_dim, triCount]
    have hle : k - e ≤ k := by omega
    exact Nat.div_le_div_right (by nlinarith)
  let B := D_dim - K_dim
  have hBD : B + 1 + K_dim = D_dim + 1 := by omega
  let E_basis : ℕ → ℕ → ℕ → ℚ := fun m i j => if (i, j) = triDec m then 1 else 0
  let Q_op : ℕ → ℕ → ℕ → ℚ := fun idx =>
    if idx < B + 1 then Ps idx else weylMul (k - e) e (E_basis (idx - (B + 1))) P
  let V : ℕ → ℕ → ℚ := fun idx m => Q_op idx (triDec m).1 (triDec m).2
  rcases linDep_of_gt D_dim (B + 1 + K_dim) (by omega) V with ⟨c, ⟨idx_w, hidx_w, hc_w⟩, hV⟩
  have hQ_zero : ∀ i j, i + j ≤ k →
      sumQ (B + 1 + K_dim) (fun idx => c idx * Q_op idx i j) = 0 := by
    intro i j hij
    have hm : triEnc i j < D_dim := triEnc_lt_triCount i j k hij
    have hv := hV (triEnc i j) hm
    simpa only [V, triDec_triEnc] using hv
  have hhead_nz : ∃ idx, idx < B + 1 ∧ c idx ≠ 0 := by
    by_contra hno
    push_neg at hno
    have htail_nz : ∃ m, m < K_dim ∧ c (B + 1 + m) ≠ 0 := by
      by_cases hlt : idx_w < B + 1
      · exact False.elim (hc_w (hno idx_w hlt))
      · refine ⟨idx_w - (B + 1), by omega, ?_⟩
        have heq : B + 1 + (idx_w - (B + 1)) = idx_w := by omega
        rw [heq]; exact hc_w
    rcases htail_nz with ⟨m₀, hm₀K, hcm₀⟩
    let R : ℕ → ℕ → ℚ := fun i j => sumQ K_dim (fun m => c (B + 1 + m) * E_basis m i j)
    have hRnz : isNonzeroOp (k - e) R := by
      have hsum_le : (triDec m₀).1 + (triDec m₀).2 ≤ k - e := triDec_sum_le hm₀K
      refine ⟨(triDec m₀).1, (triDec m₀).2, hsum_le, ?_⟩
      have hval : R (triDec m₀).1 (triDec m₀).2 = c (B + 1 + m₀) := by
        simp only [R]
        rw [sumQ_single K_dim m₀ hm₀K _ (fun m _ hne => ?_)]
        · simp [E_basis]
        · have hpair : ((triDec m₀).1, (triDec m₀).2) ≠ triDec m := by
            intro heq
            apply hne
            apply triDec_inj
            exact heq.symm
          simp [E_basis, hpair]
      rw [hval]
      exact hcm₀
    have hmul_nz := part1_isNonzeroOp_mul (k - e) e R P hRnz hPnz
    have hke : k - e + e = k := Nat.sub_add_cancel hk
    rw [hke] at hmul_nz
    rcases hmul_nz with ⟨u, v, huv, hmul_ne⟩
    apply hmul_ne
    have hmul_sum : weylMul (k - e) e R P u v =
        sumQ K_dim (fun m => c (B + 1 + m) * weylMul (k - e) e (E_basis m) P u v) :=
      weylMul_sumQ_left (k - e) e K_dim (fun m => c (B + 1 + m)) E_basis P u v
    rw [hmul_sum]
    have hfull := hQ_zero u v huv
    rw [sumQ_shift_add (B + 1) K_dim] at hfull
    have hhead0 : sumQ (B + 1) (fun idx => c idx * Q_op idx u v) = 0 :=
      sumQ_zero_fun (B + 1) _ (fun idx hidx => by rw [hno idx hidx, zero_mul])
    rw [hhead0, zero_add] at hfull
    have htail_eq : sumQ K_dim (fun m => c (B + 1 + m) * weylMul (k - e) e (E_basis m) P u v) =
        sumQ K_dim (fun m => c (B + 1 + m) * Q_op (B + 1 + m) u v) := by
      refine sumQ_congr (fun m _ => ?_)
      simp only [Q_op, if_neg (by omega : ¬ (B + 1 + m < B + 1)), Nat.add_sub_cancel_left]
    rw [htail_eq, hfull]
  refine ⟨c, hhead_nz, fun n => ?_⟩
  have hact_zero : sumQ (B + 1 + K_dim) (fun idx => c idx * weylAct k (Q_op idx) F n) = 0 := by
    rw [← weylAct_sumQ_op]
    rw [weylAct_congr_op k _ (fun _ _ => 0) F (fun i j hij => hQ_zero i j hij) n]
    simp only [weylAct_eq_square]
    exact sumQ_zero_fun (k + 1) _ (fun i _ => sumQ_zero_fun (k + 1) _ (fun j _ => by
      split_ifs <;> simp))
  rw [sumQ_shift_add (B + 1) K_dim] at hact_zero
  have htail0 : sumQ K_dim (fun m => c (B + 1 + m) * weylAct k (Q_op (B + 1 + m)) F n) = 0 := by
    refine sumQ_zero_fun K_dim _ (fun m hm => ?_)
    have hqop : Q_op (B + 1 + m) = weylMul (k - e) e (E_basis m) P := by
      simp only [Q_op, if_neg (by omega : ¬ (B + 1 + m < B + 1)), Nat.add_sub_cancel_left]
    rw [hqop]
    have hke : k - e + e = k := Nat.sub_add_cancel hk
    have hact_m : weylAct (k - e + e) (weylMul (k - e) e (E_basis m) P) F n = 0 := by
      rw [part1_weylAct_mul]
      have hann : weylAct e P F = fun _ => 0 := funext hPann
      rw [hann]
      simp only [weylAct_eq_square]
      exact sumQ_zero_fun (k - e + 1) _ (fun i _ => sumQ_zero_fun (k - e + 1) _ (fun j _ => by
        split_ifs
        · have hz : iter j D (fun _ => 0) = fun _ => 0 := funext (iter_D_zero j)
          rw [hz, iter_X_zero, mul_zero]
        · rfl))
    rw [hke] at hact_m
    rw [hact_m, mul_zero]
  rw [htail0, add_zero] at hact_zero
  have hhead_eq : sumQ (B + 1) (fun idx => c idx * weylAct k (Ps idx) F n) =
      sumQ (B + 1) (fun idx => c idx * weylAct k (Q_op idx) F n) := by
    refine sumQ_congr (fun idx hidx => ?_)
    simp only [Q_op, if_pos hidx]
  change sumQ (B + 1) (fun idx => c idx * weylAct k (Ps idx) F n) = 0
  rw [hhead_eq, hact_zero]

lemma part2_holonomic_to_dfinite (F : ℕ → ℚ)
    (hdim : ∃ c c0 : ℕ, ∀ k : ℕ, dimLe k F (c * k + c0)) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ P : ℕ → ℕ → ℚ,
      inBernstein e P ∧ isNonzeroOp e P ∧ ∀ n, weylAct e P F n = 0 := by
  rcases hdim with ⟨c, c0, hdim⟩
  let e := 2 * c + c0 + 1
  have he1 : 1 ≤ e := by omega
  have hbound : c * e + c0 + 1 ≤ triCount e := by
    simp only [triCount]
    have h2 : 2 * (c * e + c0 + 1) ≤ e * (e + 1) + 2 * e + 2 := by
      have : e = 2 * c + c0 + 1 := rfl
      nlinarith
    have h3 : (e + 1) * (e + 2) = e * (e + 1) + 2 * e + 2 := by ring
    rw [h3]
    omega
  let E_basis : ℕ → ℕ → ℕ → ℚ := fun m i j => if (i, j) = triDec m then 1 else 0
  rcases hdim e E_basis with ⟨coeff, ⟨idx₀, hidx₀, hcoeff₀⟩, hann⟩
  let M := c * e + c0 + 1
  let P : ℕ → ℕ → ℚ := fun i j => sumQ M (fun idx => coeff idx * E_basis idx i j)
  refine ⟨e, he1, P, ?_, ?_, ?_⟩
  · intro i j hij
    refine sumQ_zero_fun M _ (fun idx hidx => ?_)
    have hle : (triDec idx).1 + (triDec idx).2 ≤ e := triDec_sum_le (by omega)
    have hne : (i, j) ≠ triDec idx := by
      intro heq
      have hi : i = (triDec idx).1 := congrArg Prod.fst heq
      have hj : j = (triDec idx).2 := congrArg Prod.snd heq
      omega
    simp [E_basis, hne]
  · have hle : (triDec idx₀).1 + (triDec idx₀).2 ≤ e := triDec_sum_le (by omega)
    refine ⟨(triDec idx₀).1, (triDec idx₀).2, hle, ?_⟩
    have hval : P (triDec idx₀).1 (triDec idx₀).2 = coeff idx₀ := by
      simp only [P]
      rw [sumQ_single M idx₀ hidx₀ _ (fun idx _ hne => ?_)]
      · simp [E_basis]
      · have hpair : ((triDec idx₀).1, (triDec idx₀).2) ≠ triDec idx := by
          intro heq
          apply hne
          apply triDec_inj
          exact heq.symm
        simp [E_basis, hpair]
    rw [hval]
    exact hcoeff₀
  · intro n
    simp only [P]
    rw [weylAct_sumQ_op]
    exact hann n

/-! ### Part 3: Multiplicity-to-(Order, Degree) trade-off bounds -/

def gridPair (r idx : ℕ) : ℕ × ℕ := (idx / (r + 1), idx % (r + 1))

lemma gridPair_inj {r m n : ℕ} (h : gridPair r m = gridPair r n) : m = n := by
  have h1 : m / (r + 1) = n / (r + 1) := congrArg Prod.fst h
  have h2 : m % (r + 1) = n % (r + 1) := congrArg Prod.snd h
  have hm := Nat.div_add_mod m (r + 1)
  have hn := Nat.div_add_mod n (r + 1)
  rw [← hm, ← hn, h1, h2]

lemma part3_tradeoff (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe k F (c * k + c0))
    (r d : ℕ) (hlt : c * (r + d) + c0 < (r + 1) * (d + 1)) :
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, weylAct (r + d) P F n = 0) := by
  let G_basis : ℕ → ℕ → ℕ → ℚ := fun idx i j => if (i, j) = gridPair r idx then 1 else 0
  rcases hdim (r + d) G_basis with ⟨coeff, ⟨idx₀, hidx₀, hcoeff₀⟩, hann⟩
  let M := c * (r + d) + c0 + 1
  have hMle : M ≤ (d + 1) * (r + 1) := by
    have : (r + 1) * (d + 1) = (d + 1) * (r + 1) := mul_comm _ _
    omega
  let P : ℕ → ℕ → ℚ := fun i j => sumQ M (fun idx => coeff idx * G_basis idx i j)
  have hgrid_bound : ∀ idx < M, (gridPair r idx).1 ≤ d ∧ (gridPair r idx).2 ≤ r := by
    intro idx hidx
    have hidx' : idx < (d + 1) * (r + 1) := by omega
    have hdiv : idx / (r + 1) < d + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hmod : idx % (r + 1) < r + 1 := Nat.mod_lt idx (by omega)
    simp only [gridPair]
    exact ⟨by omega, by omega⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i j hi
    refine sumQ_zero_fun M _ (fun idx hidx => ?_)
    have hb := (hgrid_bound idx hidx).1
    have hne : (i, j) ≠ gridPair r idx := fun heq => by
      have : i = (gridPair r idx).1 := congrArg Prod.fst heq
      omega
    simp [G_basis, hne]
  · intro i j hj
    refine sumQ_zero_fun M _ (fun idx hidx => ?_)
    have hb := (hgrid_bound idx hidx).2
    have hne : (i, j) ≠ gridPair r idx := fun heq => by
      have : j = (gridPair r idx).2 := congrArg Prod.snd heq
      omega
    simp [G_basis, hne]
  · have hb := hgrid_bound idx₀ hidx₀
    refine ⟨(gridPair r idx₀).1, (gridPair r idx₀).2, hb.1, hb.2, ?_⟩
    have hval : P (gridPair r idx₀).1 (gridPair r idx₀).2 = coeff idx₀ := by
      simp only [P]
      rw [sumQ_single M idx₀ hidx₀ _ (fun idx _ hne => ?_)]
      · simp [G_basis]
      · have hpair : ((gridPair r idx₀).1, (gridPair r idx₀).2) ≠ gridPair r idx := by
          intro heq
          apply hne
          exact gridPair_inj heq.symm
        simp [G_basis, hpair]
    rw [hval]
    exact hcoeff₀
  · intro n
    simp only [P]
    rw [weylAct_sumQ_op]
    exact hann n

lemma part3_fix_r (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe k F (c * k + c0))
    (r : ℕ) (hcr : c ≤ r) :
    let d := (c * r + c0) / (r + 1 - c)
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, weylAct (r + d) P F n = 0) := by
  intro d
  have hq : 0 < r + 1 - c := by omega
  have hdiv : c * r + c0 < (r + 1 - c) * (d + 1) := by
    have h1 := Nat.div_add_mod (c * r + c0) (r + 1 - c)
    have h2 := Nat.mod_lt (c * r + c0) hq
    have hd : d = (c * r + c0) / (r + 1 - c) := rfl
    nlinarith
  have hlt : c * (r + d) + c0 < (r + 1) * (d + 1) := by
    have hsplit : (r + 1 - c) * (d + 1) + c * (d + 1) = (r + 1) * (d + 1) := by
      have : (r + 1 - c) + c = r + 1 := by omega
      nlinarith
    nlinarith
  exact part3_tradeoff F c c0 hdim r d hlt

lemma part3_fix_d (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe k F (c * k + c0))
    (d : ℕ) (hcd : c ≤ d) :
    let r := (c * d + c0) / (d + 1 - c)
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, weylAct (r + d) P F n = 0) := by
  intro r
  have hq : 0 < d + 1 - c := by omega
  have hdiv : c * d + c0 < (d + 1 - c) * (r + 1) := by
    have h1 := Nat.div_add_mod (c * d + c0) (d + 1 - c)
    have h2 := Nat.mod_lt (c * d + c0) hq
    have hr : r = (c * d + c0) / (d + 1 - c) := rfl
    nlinarith
  have hlt : c * (r + d) + c0 < (r + 1) * (d + 1) := by
    have hsplit : (d + 1 - c) * (r + 1) + c * (r + 1) = (d + 1) * (r + 1) := by
      have : (d + 1 - c) + c = d + 1 := by omega
      nlinarith
    nlinarith
  exact part3_tradeoff F c c0 hdim r d hlt

/-! ### Part 4: Concrete verification on `exp(x)` and `f_d(h)` -/

lemma dimLe_zero_one (F : ℕ → ℚ) : dimLe 0 F 1 := by
  intro Ps
  let a := Ps 0 0 0
  let b := Ps 1 0 0
  let c : ℕ → ℚ := fun idx =>
    if idx = 0 then (if a = 0 ∧ b = 0 then 1 else b)
    else if idx = 1 then -a
    else 0
  refine ⟨c, ?_, ?_⟩
  · by_cases hab : a = 0 ∧ b = 0
    · exact ⟨0, by omega, by simp [c, hab]⟩
    · by_cases hb : b = 0
      · have ha : a ≠ 0 := fun h => hab ⟨h, hb⟩
        exact ⟨1, by omega, by simp [c, ha]⟩
      · exact ⟨0, by omega, by simp [c, hab, hb]⟩
  · intro n
    simp only [sumQ_succ, sumQ_zero, zero_add, weylAct, Nat.zero_add, Nat.sub_zero,
      iter_zero]
    simp only [c, if_pos rfl, if_neg (by omega : (1 : ℕ) ≠ 0), if_true]
    by_cases hab : a = 0 ∧ b = 0
    · simp only [if_pos hab]
      have ha0 : a = 0 := hab.1
      have hp0 : Ps 0 0 0 = 0 := hab.1
      rw [hp0, ha0]
      ring
    · simp only [if_neg hab]
      ring

lemma part4_exp :
    let expSeries : ℕ → ℚ := fun n => 1 / ((Nat.factorial n : ℕ) : ℚ)
    let Pexp : ℕ → ℕ → ℚ := fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    (∃ n, expSeries n ≠ 0) ∧
    (∀ n, weylAct 1 Pexp expSeries n = 0) ∧
    (∀ k : ℕ, ¬ linDep (k + 1) (fun idx => iter idx X expSeries) ∧
              dimLe k expSeries (k + 1)) := by
  intro expSeries Pexp
  have hexp_nz : ∃ n, expSeries n ≠ 0 := ⟨0, by simp [expSeries]⟩
  have hexp_ann : ∀ n, weylAct 1 Pexp expSeries n = 0 := by
    intro n
    simp only [weylAct, sumQ_succ, sumQ_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel,
      iter_zero, iter_succ, Pexp, D, expSeries]
    norm_num
    have hfac1 : ((Nat.factorial (n + 1) : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * ((Nat.factorial n : ℕ) : ℚ) := by
      exact_mod_cast Nat.factorial_succ n
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hf : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    rw [hfac1]
    field_simp
    push_cast
    ring
  refine ⟨hexp_nz, hexp_ann, fun k => ?_⟩
  refine ⟨part2_bernstein_lower expSeries hexp_nz k, ?_⟩
  cases k with
  | zero => exact dimLe_zero_one expSeries
  | succ k' =>
    have hPnz : isNonzeroOp 1 Pexp := ⟨0, 0, by omega, by simp [Pexp]⟩
    have hbound := part2_dim_bound expSeries 1 (le_refl 1) Pexp hPnz hexp_ann (k' + 1) (by omega)
    have hdiff : ((k' + 1 + 1) * (k' + 1 + 2)) / 2 - ((k' + 1 - 1 + 1) * (k' + 1 - 1 + 2)) / 2 =
        k' + 1 + 1 := by
      have hk1 : k' + 1 - 1 + 1 = k' + 1 := by omega
      have hk2 : k' + 1 - 1 + 2 = k' + 2 := by omega
      rw [hk1, hk2, mul_succ_div_two (k' + 1)]
      have hk12 : k' + 1 + 1 = k' + 2 := by omega
      rw [hk12]
      omega
    rwa [hdiff] at hbound

lemma prodQ_const (d : ℕ) (cG : ℚ) : prodQ d (fun _ => cG) = cG ^ d := by
  induction d with
  | zero => simp [prodQ]
  | succ d ih =>
    simp only [prodQ] at ih ⊢
    rw [ih, pow_succ]

lemma alt_choose_sum_zero (m : ℕ) :
    sumQ (m + 2) (fun k0 =>
      (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
        ((Nat.choose (m + 1) k0 : ℕ) : ℚ)) = 0 := by
  let sgn : ℕ → ℚ := fun k => if (k + 1) % 2 = 0 then 1 else -1
  have hsgn : ∀ k, sgn (k + 1) = - sgn k := by
    intro k
    simp only [sgn]
    by_cases h : (k + 1) % 2 = 0
    · have h2 : (k + 1 + 1) % 2 ≠ 0 := by omega
      rw [if_pos h, if_neg h2]
    · have h2 : (k + 1 + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h2]
      norm_num
  have hsplit : sumQ (m + 2) (fun k0 => sgn k0 * ((Nat.choose (m + 1) k0 : ℕ) : ℚ)) =
      sgn 0 * ((Nat.choose m 0 : ℕ) : ℚ) +
        sumQ (m + 1) (fun j => sgn (j + 1) * ((Nat.choose m j : ℕ) : ℚ) +
          sgn (j + 1) * ((Nat.choose m (j + 1) : ℕ) : ℚ)) := by
    rw [sumQ_succ_shift]
    congr 1
    · simp [Nat.choose_zero_right]
    · refine sumQ_congr (fun j _ => ?_)
      have hch : Nat.choose (m + 1) (j + 1) = Nat.choose m j + Nat.choose m (j + 1) :=
        Nat.choose_succ_succ' m j
      have hq : ((Nat.choose (m + 1) (j + 1) : ℕ) : ℚ) =
          ((Nat.choose m j : ℕ) : ℚ) + ((Nat.choose m (j + 1) : ℕ) : ℚ) := by
        exact_mod_cast hch
      rw [hq, mul_add]
  have hrhs : sgn 0 * ((Nat.choose m 0 : ℕ) : ℚ) +
      sumQ (m + 1) (fun j => sgn (j + 1) * ((Nat.choose m j : ℕ) : ℚ) +
        sgn (j + 1) * ((Nat.choose m (j + 1) : ℕ) : ℚ)) =
      sumQ (m + 2) (fun k0 => sgn k0 * ((Nat.choose m k0 : ℕ) : ℚ)) -
        sumQ (m + 1) (fun j => sgn j * ((Nat.choose m j : ℕ) : ℚ)) := by
    rw [sumQ_add, sumQ_succ_shift (m + 1) (fun k0 => sgn k0 * ((Nat.choose m k0 : ℕ) : ℚ))]
    have hneg : sumQ (m + 1) (fun j => sgn (j + 1) * ((Nat.choose m j : ℕ) : ℚ)) =
        - sumQ (m + 1) (fun j => sgn j * ((Nat.choose m j : ℕ) : ℚ)) := by
      have h1 : (fun j => sgn (j + 1) * ((Nat.choose m j : ℕ) : ℚ)) =
          (fun j => (-1 : ℚ) * (sgn j * ((Nat.choose m j : ℕ) : ℚ))) := by
        funext j; rw [hsgn j]; ring
      rw [h1, sumQ_mul_left]
      ring
    rw [hneg]
    ring
  have htrunc : sumQ (m + 2) (fun k0 => sgn k0 * ((Nat.choose m k0 : ℕ) : ℚ)) =
      sumQ (m + 1) (fun j => sgn j * ((Nat.choose m j : ℕ) : ℚ)) := by
    rw [sumQ_succ, Nat.choose_eq_zero_of_lt (by omega : m < m + 1), Nat.cast_zero, mul_zero, add_zero]
  change sumQ (m + 2) (fun k0 => sgn k0 * ((Nat.choose (m + 1) k0 : ℕ) : ℚ)) = 0
  rw [hsplit, hrhs, htrunc, sub_self]

lemma part4_egf (cG h : ℚ) (hcG : cG ≠ 0) :
    let G : ℚ → ℚ := fun _ => cG
    let f_coeff : ℕ → ℚ := fun d =>
      sumQ d (fun k0 =>
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
          ((Nat.choose (d - 1) k0 : ℕ) : ℚ) *
          prodQ d (fun i0 => G ((((i0 + 1 : ℕ) : ℚ) - ((k0 + 1 : ℕ) : ℚ)) * h)))
    let F_egf : ℕ → ℚ := fun d =>
      match d with
      | 0 => 0
      | d + 1 => f_coeff (d + 1) / ((Nat.factorial (d + 1) : ℕ) : ℚ)
    let P_egf : ℕ → ℕ → ℚ := fun i j =>
      if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    f_coeff 1 = -cG ∧
    (∀ d : ℕ, 2 ≤ d → f_coeff d = 0) ∧
    (∃ n, F_egf n ≠ 0) ∧
    (∀ n, weylAct 2 P_egf F_egf n = 0) := by
  intro G f_coeff F_egf P_egf
  have hf_simp : ∀ d, f_coeff d =
      sumQ d (fun k0 =>
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
          ((Nat.choose (d - 1) k0 : ℕ) : ℚ)) * cG ^ d := by
    intro d
    simp only [f_coeff, G, prodQ_const, ← sumQ_mul_right]
  have hf1 : f_coeff 1 = -cG := by
    rw [hf_simp 1]
    simp [sumQ]
  have hf2 : ∀ d : ℕ, 2 ≤ d → f_coeff d = 0 := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    rw [hf_simp (m + 2)]
    have hm : m + 2 - 1 = m + 1 := by omega
    rw [hm, alt_choose_sum_zero m, zero_mul]
  have hF1 : F_egf 1 = -cG := by
    simp only [F_egf, hf1]
    norm_num
  have hF_nz : ∃ n, F_egf n ≠ 0 := ⟨1, by rw [hF1]; exact neg_ne_zero.mpr hcG⟩
  have hF_ann : ∀ n, weylAct 2 P_egf F_egf n = 0 := by
    intro n
    simp only [weylAct, sumQ_succ, sumQ_zero, zero_add, P_egf, iter_zero, iter_succ]
    norm_num
    have hact : (-1 : ℚ) * F_egf n + X (D F_egf) n = X (D F_egf) n - F_egf n := by ring
    have hsub : X (D F_egf) n - F_egf n = 0 := by
      cases n with
      | zero => simp [X, F_egf]
      | succ m =>
        cases m with
        | zero =>
          simp only [X, D, hF1]
          norm_num
        | succ m' =>
          have hF0 : F_egf (m' + 2) = 0 := by
            simp only [F_egf, hf2 (m' + 2) (by omega), zero_div]
          simp only [X, D, hF0]
          ring
    linarith
  exact ⟨hf1, hf2, hF_nz, hF_ann⟩

end OMA.P_mo_285581

theorem OMA.solution : type_of% @OMA.S_mo_285581.main := by
  exact ⟨⟨OMA.P_mo_285581.D_X_comm,
          OMA.P_mo_285581.part1_inBernstein,
          OMA.P_mo_285581.part1_weylAct_mul,
          OMA.P_mo_285581.part1_isNonzeroOp_mul⟩,
         ⟨OMA.P_mo_285581.part2_bernstein_lower,
          OMA.P_mo_285581.part2_dim_bound,
          OMA.P_mo_285581.part2_holonomic_to_dfinite⟩,
         ⟨OMA.P_mo_285581.part3_tradeoff,
          OMA.P_mo_285581.part3_fix_r,
          OMA.P_mo_285581.part3_fix_d⟩,
         ⟨OMA.P_mo_285581.part4_exp,
          OMA.P_mo_285581.part4_egf⟩⟩
