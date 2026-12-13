import OMAStatements.S_mo_206362
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

open OMA.S_mo_206362

namespace OMA.P_mo_206362

/-! ### Part 1a: Helpers for finSum -/

lemma finSum_zero {K : Type} [Field K] (n : Nat) :
    finSum n (fun _ : Nat => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

lemma finSum_congr {K : Type} [Field K] {n : Nat} {F G : Nat → K}
    (h : ∀ j < n, F j = G j) : finSum n F = finSum n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

lemma finSum_eq_zero {K : Type} [Field K] {n : Nat} {F : Nat → K}
    (h : ∀ j < n, F j = 0) : finSum n F = 0 := by
  rw [finSum_congr h, finSum_zero]

lemma finSum_add {K : Type} [Field K] (n : Nat) (F G : Nat → K) :
    finSum n (fun j => F j + G j) = finSum n F + finSum n G := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

lemma finSum_mul_left {K : Type} [Field K] (n : Nat) (c : K) (F : Nat → K) :
    finSum n (fun j => c * F j) = c * finSum n F := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

lemma finSum_succ_first {K : Type} [Field K] (n : Nat) (F : Nat → K) :
    finSum (n + 1) F = F 0 + finSum n (fun j => F (j + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    calc finSum (n + 2) F
        = finSum (n + 1) F + F (n + 1) := rfl
      _ = (F 0 + finSum n (fun j => F (j + 1))) + F (n + 1) := by rw [ih]
      _ = F 0 + (finSum n (fun j => F (j + 1)) + F (n + 1)) := add_assoc _ _ _
      _ = F 0 + finSum (n + 1) (fun j => F (j + 1)) := rfl

lemma finSum_rev {K : Type} [Field K] (n : Nat) (F : Nat → K) :
    finSum n (fun j => F (n - 1 - j)) = finSum n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_first]
    have h1 : finSum n (fun j => F (n + 1 - 1 - (j + 1))) = finSum n (fun j => F (n - 1 - j)) := by
      apply finSum_congr
      intro j hj
      congr 1
      omega
    rw [show n + 1 - 1 - 0 = n by omega, h1, ih, add_comm]
    rfl

lemma finSum_shift_left {K : Type} [Field K] (d n : Nat) (F : Nat → K)
    (h0 : ∀ j < d, F j = 0) :
    finSum (d + n) F = finSum n (fun j => F (d + j)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact finSum_eq_zero h0
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [finSum, ih]

lemma finSum_append_zero {K : Type} [Field K] (n m : Nat) (F : Nat → K)
    (h0 : ∀ j, n ≤ j → j < n + m → F j = 0) :
    finSum (n + m) F = finSum n F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [finSum]
    rw [h0 (n + m) (Nat.le_add_right n m) (by omega), add_zero]
    exact ih (fun j hj1 hj2 => h0 j hj1 (by omega))

lemma finSum_single {K : Type} [Field K] (n i : Nat) (hi : i < n) (F : Nat → K)
    (h0 : ∀ j < n, j ≠ i → F j = 0) : finSum n F = F i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    simp only [finSum]
    by_cases hni : i = n
    · subst hni
      rw [finSum_eq_zero (fun j hj => h0 j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)), zero_add]
    · have hi' : i < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hni
      rw [ih hi' (fun j hj hne => h0 j (Nat.lt_succ_of_lt hj) hne)]
      rw [h0 n (Nat.lt_succ_self n) (Ne.symm hni), add_zero]

lemma finSum_scale {K : Type} [Field K] (n : Nat) (hn : 0 < n) (m : Nat) (F : Nat → K)
    (h0 : ∀ j, j % n ≠ 0 → F j = 0) :
    finSum (n * m + 1) F = finSum (m + 1) (fun j => F (n * j)) := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    have hsplit : n * (m + 1) + 1 = (n * m + 1) + (n - 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsplit]
    change finSum ((n * m + 1) + (n - 1)) F + F ((n * m + 1) + (n - 1)) =
      finSum (m + 1) (fun j => F (n * j)) + F (n * (m + 1))
    rw [finSum_append_zero (n * m + 1) (n - 1) F]
    · rw [ih, show (n * m + 1) + (n - 1) = n * (m + 1) by rw [Nat.mul_add, Nat.mul_one]; omega]
    · intro j hj1 hj2
      apply h0 j
      intro hmod
      have hdiv : n ∣ j := Nat.dvd_of_mod_eq_zero hmod
      rcases hdiv with ⟨q, hq⟩
      subst hq
      by_cases hqm : q ≤ m
      · have hle : n * q ≤ n * m := Nat.mul_le_mul_left n hqm
        omega
      · have hlt : m + 1 ≤ q := by omega
        have hge : n * (m + 1) ≤ n * q := Nat.mul_le_mul_left n hlt
        rw [Nat.mul_add, Nat.mul_one] at hge
        omega

/-! ### Part 1b: Formal Laurent Series Operations -/

lemma laurentEq_refl {K : Type} [Field K] (f : LaurentSeries K) : laurentEq f f :=
  fun _ => rfl

lemma laurentEq_symm {K : Type} [Field K] {f g : LaurentSeries K} (h : laurentEq f g) :
    laurentEq g f :=
  fun k => (h k).symm

lemma laurentEq_trans {K : Type} [Field K] {f g h : LaurentSeries K}
    (h1 : laurentEq f g) (h2 : laurentEq g h) : laurentEq f h :=
  fun k => (h1 k).trans (h2 k)

lemma laurentAdd_congr {K : Type} [Field K] {f1 f2 g1 g2 : LaurentSeries K}
    (hf : laurentEq f1 f2) (hg : laurentEq g1 g2) :
    laurentEq (laurentAdd f1 g1) (laurentAdd f2 g2) := by
  intro k
  simp [laurentAdd, hf k, hg k]

lemma laurentAdd_zero_left {K : Type} [Field K] (f : LaurentSeries K) :
    laurentEq (laurentAdd (laurentZero K) f) f := by
  intro k
  simp [laurentAdd, laurentZero]

def mulSum {K : Type} [Field K] (f g : LaurentSeries K) (Bf Bg k : Int) : K :=
  if k < Bf + Bg then 0
  else finSum ((k - (Bf + Bg)).toNat + 1)
    (fun j => f.coeff (Bf + (j : Int)) * g.coeff (k - (Bf + (j : Int))))

lemma mulSum_lower {K : Type} [Field K] (f g : LaurentSeries K)
    (Bf' Bf Bg' Bg k : Int)
    (hBf : Bf' ≤ Bf) (hBg : Bg' ≤ Bg)
    (hf : ∀ i < Bf, f.coeff i = 0)
    (hg : ∀ j < Bg, g.coeff j = 0) :
    mulSum f g Bf' Bg' k = mulSum f g Bf Bg k := by
  unfold mulSum
  by_cases hk1 : k < Bf' + Bg'
  · have hk2 : k < Bf + Bg := by omega
    simp [hk1, hk2]
  · by_cases hk2 : k < Bf + Bg
    · simp only [hk1, hk2, ↓reduceIte]
      apply finSum_eq_zero
      intro j _
      by_cases hfj : Bf' + (j : Int) < Bf
      · rw [hf _ hfj, zero_mul]
      · have hgj : k - (Bf' + (j : Int)) < Bg := by omega
        rw [hg _ hgj, mul_zero]
    · simp only [hk1, hk2, ↓reduceIte]
      set df := (Bf - Bf').toNat
      set dg := (Bg - Bg').toNat
      set N := (k - (Bf + Bg)).toNat + 1
      have hlen : (k - (Bf' + Bg')).toNat + 1 = df + N + dg := by omega
      rw [hlen]
      rw [finSum_append_zero (df + N) dg]
      · rw [finSum_shift_left df N]
        · apply finSum_congr
          intro j _
          have hidx : Bf' + ((df + j : Nat) : Int) = Bf + (j : Int) := by omega
          rw [hidx]
        · intro j hj
          have hlt : Bf' + (j : Int) < Bf := by omega
          rw [hf _ hlt, zero_mul]
      · intro j hj1 _
        have hlt : k - (Bf' + (j : Int)) < Bg := by omega
        rw [hg _ hlt, mul_zero]

lemma laurentMul_coeff_rebound {K : Type} [Field K] (f g : LaurentSeries K)
    (Bf Bg : Int)
    (hf : ∀ i < Bf, f.coeff i = 0)
    (hg : ∀ j < Bg, g.coeff j = 0) (k : Int) :
    (laurentMul f g).coeff k = mulSum f g Bf Bg k := by
  change mulSum f g f.bound g.bound k = mulSum f g Bf Bg k
  have h1 := mulSum_lower f g (min f.bound Bf) f.bound (min g.bound Bg) g.bound
    (Int.min_le_left _ _) (Int.min_le_left _ _) f.zero_lt g.zero_lt (k := k)
  have h2 := mulSum_lower f g (min f.bound Bf) Bf (min g.bound Bg) Bg
    (Int.min_le_right _ _) (Int.min_le_right _ _) hf hg (k := k)
  exact h1.symm.trans h2

lemma laurentMul_congr {K : Type} [Field K] {f1 f2 g1 g2 : LaurentSeries K}
    (hf : laurentEq f1 f2) (hg : laurentEq g1 g2) :
    laurentEq (laurentMul f1 g1) (laurentMul f2 g2) := by
  intro k
  have hf2 : ∀ i < f1.bound, f2.coeff i = 0 := fun i hi => by rw [← hf i]; exact f1.zero_lt i hi
  have hg2 : ∀ j < g1.bound, g2.coeff j = 0 := fun j hj => by rw [← hg j]; exact g1.zero_lt j hj
  rw [laurentMul_coeff_rebound f2 g2 f1.bound g1.bound hf2 hg2 k]
  change mulSum f1 g1 f1.bound g1.bound k = mulSum f2 g2 f1.bound g1.bound k
  unfold mulSum
  split
  · rfl
  · apply finSum_congr
    intro j _
    rw [hf, hg]

lemma laurentMul_comm {K : Type} [Field K] (f g : LaurentSeries K) :
    laurentEq (laurentMul f g) (laurentMul g f) := by
  intro k
  change mulSum f g f.bound g.bound k = mulSum g f g.bound f.bound k
  unfold mulSum
  rw [Int.add_comm f.bound g.bound]
  split
  · rfl
  · rw [← finSum_rev]
    apply finSum_congr
    intro j _
    have hidx1 : f.bound + (((k - (g.bound + f.bound)).toNat + 1 - 1 - j : Nat) : Int) =
        k - (g.bound + (j : Int)) := by omega
    rw [hidx1, sub_sub_cancel, mul_comm]

lemma laurentMul_one_left {K : Type} [Field K] (f : LaurentSeries K) :
    laurentEq (laurentMul (laurentOne K) f) f := by
  intro k
  change mulSum (laurentOne K) f 0 f.bound k = f.coeff k
  unfold mulSum
  rw [Int.zero_add]
  by_cases hk : k < f.bound
  · simp [hk, f.zero_lt k hk]
  · simp only [hk, ↓reduceIte]
    have hsingle : finSum ((k - f.bound).toNat + 1)
        (fun j => (laurentOne K).coeff (0 + (j : Int)) * f.coeff (k - (0 + (j : Int)))) =
        (laurentOne K).coeff (0 + (0 : Int)) * f.coeff (k - (0 + (0 : Int))) := by
      apply finSum_single ((k - f.bound).toNat + 1) 0 (Nat.zero_lt_succ _)
      intro j _ hj0
      simp [laurentOne, hj0]
    rw [hsingle]
    simp [laurentOne]

lemma laurentMul_one_right {K : Type} [Field K] (f : LaurentSeries K) :
    laurentEq (laurentMul f (laurentOne K)) f :=
  laurentEq_trans (laurentMul_comm f (laurentOne K)) (laurentMul_one_left f)

lemma laurentMul_zero_right {K : Type} [Field K] (f : LaurentSeries K) :
    laurentEq (laurentMul f (laurentZero K)) (laurentZero K) := by
  intro k
  change mulSum f (laurentZero K) f.bound 0 k = (laurentZero K).coeff k
  unfold mulSum
  split
  · rfl
  · apply finSum_eq_zero
    intro j _
    simp [laurentZero]

lemma laurentMul_T {K : Type} [Field K] (a b : Int) :
    laurentEq (laurentMul (laurentT (K := K) a) (laurentT (K := K) b)) (laurentT (K := K) (a + b)) := by
  intro k
  change mulSum (laurentT (K := K) a) (laurentT (K := K) b) a b k = (laurentT (K := K) (a + b)).coeff k
  unfold mulSum
  by_cases hk : k < a + b
  · have hne : k ≠ a + b := by omega
    simp [hk, laurentT, hne]
  · simp only [hk, ↓reduceIte]
    by_cases hkeq : k = a + b
    · subst hkeq
      have htoNat : (a + b - (a + b)).toNat = 0 := by omega
      rw [htoNat]
      simp [finSum, laurentT]
    · have hneq : k ≠ a + b := hkeq
      simp only [laurentT, hneq, ↓reduceIte]
      apply finSum_eq_zero
      intro j _
      by_cases hj0 : j = 0
      · subst hj0
        have hne2 : k - a ≠ b := by omega
        simp [hne2]
      · have hne1 : a + (j : Int) ≠ a := by omega
        simp [hne1]

/-! ### Part 1c: Formal Laurent Series Inversion -/

def invSeq {K : Type} [Field K] (f : LaurentSeries K) (k0 : Int) : Nat → K
  | 0 => (f.coeff k0)⁻¹
  | m + 1 =>
    -(f.coeff k0)⁻¹ *
      finSum (m + 1) (fun j =>
        if _hj : j ≤ m then f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j else 0)
termination_by m => m

lemma invSeq_succ {K : Type} [Field K] (f : LaurentSeries K) (k0 : Int) (hc0 : f.coeff k0 ≠ 0)
    (m : Nat) :
    finSum (m + 1) (fun j => f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j) +
      f.coeff k0 * invSeq f k0 (m + 1) = 0 := by
  have hcongr :
      finSum (m + 1) (fun j =>
        if _hj : j ≤ m then f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j else 0) =
      finSum (m + 1) (fun j => f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j) := by
    apply finSum_congr
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp hj
    simp [hjle]
  have hunfold : invSeq f k0 (m + 1) =
      -(f.coeff k0)⁻¹ *
        finSum (m + 1) (fun j =>
          if _hj : j ≤ m then f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j else 0) := by
    rw [invSeq]
  rw [hunfold, hcongr]
  set S := finSum (m + 1) (fun j => f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j)
  calc S + f.coeff k0 * (-(f.coeff k0)⁻¹ * S)
      = S - (f.coeff k0 * (f.coeff k0)⁻¹) * S := by ring
    _ = S - 1 * S := by rw [mul_inv_cancel₀ hc0]
    _ = 0 := by ring

lemma laurent_inv {K : Type} [Field K] [DecidableEq K] (f : LaurentSeries K)
    (hne : ∃ k : Int, f.coeff k ≠ 0) :
    ∃ g : LaurentSeries K,
      laurentEq (laurentMul f g) (laurentOne K) ∧
      laurentEq (laurentMul g f) (laurentOne K) := by
  classical
  have hex : ∃ j : Nat, f.coeff (f.bound + (j : Int)) ≠ 0 := by
    rcases hne with ⟨k, hk⟩
    have hkge : f.bound ≤ k := by
      by_contra hlt
      exact hk (f.zero_lt k (Int.not_le.mp hlt))
    refine ⟨(k - f.bound).toNat, ?_⟩
    have hidx : f.bound + ((k - f.bound).toNat : Int) = k := by omega
    rw [hidx]
    exact hk
  let n0 := Nat.find hex
  have hc0 : f.coeff (f.bound + (n0 : Int)) ≠ 0 := Nat.find_spec hex
  let k0 := f.bound + (n0 : Int)
  have hlt0 : ∀ k < k0, f.coeff k = 0 := by
    intro k hk
    by_cases hkb : k < f.bound
    · exact f.zero_lt k hkb
    · have hmin := Nat.find_min hex (m := (k - f.bound).toNat) (by omega)
      have hidx : f.bound + ((k - f.bound).toNat : Int) = k := by omega
      rw [hidx] at hmin
      exact Decidable.not_not.mp hmin
  let g : LaurentSeries K :=
    { coeff := fun k => if k < -k0 then 0 else invSeq f k0 (k - (-k0)).toNat
      bound := -k0
      zero_lt := fun k hk => by simp [hk] }
  have hfg : laurentEq (laurentMul f g) (laurentOne K) := by
    intro k
    rw [laurentMul_coeff_rebound f g k0 (-k0) hlt0 g.zero_lt k]
    unfold mulSum
    have hsum0 : k0 + -k0 = 0 := by omega
    rw [hsum0]
    by_cases hklt : k < 0
    · have hne0 : k ≠ 0 := by omega
      simp [hklt, laurentOne, hne0]
    · by_cases hk0 : k = 0
      · subst hk0
        have h00 : (0 - (0 : Int)).toNat = 0 := by omega
        simp [laurentOne, finSum, h00, g, invSeq]
        exact mul_inv_cancel₀ hc0
      · simp only [hklt, ↓reduceIte, laurentOne, hk0]
        set m := k.toNat - 1
        have hkm : k = ((m + 1 : Nat) : Int) := by omega
        have hlen : (k - 0).toNat + 1 = m + 1 + 1 := by omega
        rw [hlen, ← finSum_rev]
        have hcongr :
            finSum (m + 1 + 1) (fun j =>
              f.coeff (k0 + ((m + 1 + 1 - 1 - j : Nat) : Int)) *
                g.coeff (k - (k0 + ((m + 1 + 1 - 1 - j : Nat) : Int)))) =
            finSum (m + 1 + 1) (fun j =>
              f.coeff (k0 + ((m + 1 - j : Nat) : Int)) * invSeq f k0 j) := by
          apply finSum_congr
          intro j hj
          have hsub : m + 1 + 1 - 1 - j = m + 1 - j := by omega
          have hidx1 : k - (k0 + ((m + 1 - j : Nat) : Int)) = -k0 + (j : Int) := by omega
          have hnotlt : ¬ (-k0 + (j : Int) < -k0) := by omega
          have htoNat : (-k0 + (j : Int) - -k0).toNat = j := by omega
          rw [hsub, hidx1]
          simp [g, hnotlt, htoNat]
        rw [hcongr]
        simp only [finSum, Nat.sub_self, Int.ofNat_zero, add_zero]
        exact invSeq_succ f k0 hc0 m
  exact ⟨g, hfg, laurentEq_trans (laurentMul_comm g f) hfg⟩

/-! ### Part 1d: laurentScale Properties -/

lemma laurentScale_congr {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    {f g : LaurentSeries K} (h : laurentEq f g) :
    laurentEq (laurentScale n hn f) (laurentScale n hn g) := by
  intro k
  simp only [laurentScale]
  split
  · exact h (k / (n : Int))
  · rfl

lemma laurentScale_inj {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    (f g : LaurentSeries K)
    (h : laurentEq (laurentScale n hn f) (laurentScale n hn g)) :
    laurentEq f g := by
  intro k
  have hk := h ((n : Int) * k)
  have hmod : ((n : Int) * k) % (n : Int) = 0 := Int.mul_emod_right (n : Int) k
  have hne : (n : Int) ≠ 0 := by omega
  have hdiv : ((n : Int) * k) / (n : Int) = k := Int.mul_ediv_cancel_left k hne
  simpa [laurentScale, hmod, hdiv] using hk

lemma laurentScale_add {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    (f g : LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentAdd f g))
      (laurentAdd (laurentScale n hn f) (laurentScale n hn g)) := by
  intro k
  simp only [laurentScale, laurentAdd]
  split <;> simp

lemma laurentScale_mul {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    (f g : LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentMul f g))
      (laurentMul (laurentScale n hn f) (laurentScale n hn g)) := by
  intro k
  change (laurentScale n hn (laurentMul f g)).coeff k =
    mulSum (laurentScale n hn f) (laurentScale n hn g) ((n : Int) * f.bound) ((n : Int) * g.bound) k
  unfold mulSum
  by_cases hk : k < (n : Int) * f.bound + (n : Int) * g.bound
  · rw [if_pos hk]
    simp only [laurentScale]
    split
    · rename_i hmod
      have hdiv : k / (n : Int) < f.bound + g.bound := by
        have := Int.mul_ediv_add_emod k (n : Int)
        rw [hmod, Int.add_zero] at this
        have hmul : (n : Int) * (k / (n : Int)) < (n : Int) * (f.bound + g.bound) := by
          rw [this, Int.mul_add]
          exact hk
        exact (Int.mul_lt_mul_left (Int.ofNat_lt.mpr hn)).mp hmul
      simp [laurentMul, hdiv]
    · rfl
  · rw [if_neg hk]
    by_cases hmod : k % (n : Int) = 0
    · have hkeq : k = (n : Int) * (k / (n : Int)) := by
        have := Int.mul_ediv_add_emod k (n : Int)
        rw [hmod, Int.add_zero] at this
        exact this.symm
      set k' := k / (n : Int)
      have hdiv_ge : f.bound + g.bound ≤ k' := by
        have hmul : (n : Int) * (f.bound + g.bound) ≤ (n : Int) * k' := by
          rw [← hkeq, Int.mul_add]
          omega
        exact (Int.mul_le_mul_left (Int.ofNat_lt.mpr hn)).mp hmul
      set m := (k' - (f.bound + g.bound)).toNat
      have hlen : (k - ((n : Int) * f.bound + (n : Int) * g.bound)).toNat = n * m := by
        have h1 : k - ((n : Int) * f.bound + (n : Int) * g.bound) =
            (n : Int) * (k' - (f.bound + g.bound)) := by rw [hkeq]; ring
        rw [h1]
        have hm : (k' - (f.bound + g.bound)) = (m : Int) := by omega
        rw [hm]
        have hmul : (n : Int) * (m : Int) = ((n * m : Nat) : Int) := by push_cast; ring
        rw [hmul, Int.toNat_natCast]
      rw [hlen]
      let F : Nat → K := fun j =>
        (laurentScale n hn f).coeff ((n : Int) * f.bound + (j : Int)) *
          (laurentScale n hn g).coeff (k - ((n : Int) * f.bound + (j : Int)))
      have h0 : ∀ j, j % n ≠ 0 → F j = 0 := by
        intro j hj
        have hjmod : ((n : Int) * f.bound + (j : Int)) % (n : Int) ≠ 0 := by
          intro hzero
          have hdvd : (n : Int) ∣ (n : Int) * f.bound + (j : Int) := Int.dvd_of_emod_eq_zero hzero
          have hdvd2 : (n : Int) ∣ (j : Int) := (Int.dvd_add_right (Int.dvd_mul_right _ _)).mp hdvd
          have hmodj : (j : Int) % (n : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd2
          exact hj (by omega)
        dsimp only [F, laurentScale]
        rw [if_neg hjmod, zero_mul]
      change (laurentScale n hn (laurentMul f g)).coeff k = finSum (n * m + 1) F
      rw [finSum_scale n hn m F h0]
      simp only [laurentScale, hmod, ↓reduceIte, laurentMul]
      have hnotlt : ¬ (k / (n : Int) < f.bound + g.bound) := Int.not_lt.mpr hdiv_ge
      simp only [hnotlt, ↓reduceIte]
      change finSum (m + 1) (fun j => f.coeff (f.bound + (j : Int)) * g.coeff (k' - (f.bound + (j : Int)))) =
        finSum (m + 1) (fun j => F (n * j))
      apply finSum_congr
      intro j _
      have hrew1' : (n : Int) * f.bound + (n : Int) * (j : Int) = (n : Int) * (f.bound + (j : Int)) := by
        ring
      have hmod1 : ((n : Int) * f.bound + (n : Int) * (j : Int)) % (n : Int) = 0 := by
        rw [hrew1']; exact Int.mul_emod_right _ _
      have hdiv1 : ((n : Int) * f.bound + (n : Int) * (j : Int)) / (n : Int) = f.bound + (j : Int) := by
        rw [hrew1']; exact Int.mul_ediv_cancel_left _ (by omega)
      have hrew2' : k - ((n : Int) * f.bound + (n : Int) * (j : Int)) =
          (n : Int) * (k' - (f.bound + (j : Int))) := by
        rw [hkeq]; ring
      have hmod2 : (k - ((n : Int) * f.bound + (n : Int) * (j : Int))) % (n : Int) = 0 := by
        rw [hrew2']; exact Int.mul_emod_right _ _
      have hdiv2 : (k - ((n : Int) * f.bound + (n : Int) * (j : Int))) / (n : Int) =
          k' - (f.bound + (j : Int)) := by
        rw [hrew2']; exact Int.mul_ediv_cancel_left _ (by omega)
      dsimp only [F, laurentScale]
      push_cast
      rw [if_pos hmod1, if_pos hmod2, hdiv1, hdiv2]
    · simp only [laurentScale, hmod, ↓reduceIte]
      symm
      apply finSum_eq_zero
      intro j _
      by_cases hmod1 : ((n : Int) * f.bound + (j : Int)) % (n : Int) = 0
      · have hdvd1 : (n : Int) ∣ (n : Int) * f.bound + (j : Int) := Int.dvd_of_emod_eq_zero hmod1
        have hmod2 : (k - ((n : Int) * f.bound + (j : Int))) % (n : Int) ≠ 0 := by
          intro hzero
          have hdvd2 : (n : Int) ∣ k - ((n : Int) * f.bound + (j : Int)) := Int.dvd_of_emod_eq_zero hzero
          have hdvdk : (n : Int) ∣ k := by
            have := Int.dvd_add hdvd1 hdvd2
            simpa using this
          exact hmod (Int.emod_eq_zero_of_dvd hdvdk)
        rw [if_neg hmod2, mul_zero]
      · rw [if_neg hmod1, zero_mul]

lemma laurentScale_one {K : Type} [Field K] (f : LaurentSeries K) :
    laurentEq (laurentScale 1 Nat.zero_lt_one f) f := by
  intro k
  simp [laurentScale]

lemma laurentScale_scale {K : Type} [Field K] (a : Nat) (ha : 0 < a) (b : Nat) (hb : 0 < b)
    (f : LaurentSeries K) :
    laurentEq (laurentScale a ha (laurentScale b hb f))
      (laurentScale (a * b) (Nat.mul_pos ha hb) f) := by
  intro k
  simp only [laurentScale]
  have hab : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by push_cast; rfl
  rw [hab]
  by_cases hmodab : k % ((a : Int) * (b : Int)) = 0
  · have hdvd : (a : Int) * (b : Int) ∣ k := Int.dvd_of_emod_eq_zero hmodab
    rcases hdvd with ⟨q, rfl⟩
    have hmoda : ((a : Int) * (b : Int) * q) % (a : Int) = 0 := by
      rw [Int.mul_assoc]; exact Int.mul_emod_right _ _
    have hdiva : ((a : Int) * (b : Int) * q) / (a : Int) = (b : Int) * q := by
      rw [Int.mul_assoc]; exact Int.mul_ediv_cancel_left _ (by omega)
    have hmodb : ((b : Int) * q) % (b : Int) = 0 := Int.mul_emod_right _ _
    have hdivb : ((b : Int) * q) / (b : Int) = q := Int.mul_ediv_cancel_left _ (by omega)
    have hdivab : ((a : Int) * (b : Int) * q) / ((a : Int) * (b : Int)) = q :=
      Int.mul_ediv_cancel_left _ (by
        have ha0 : (0 : Int) < a := Int.ofNat_lt.mpr ha
        have hb0 : (0 : Int) < b := Int.ofNat_lt.mpr hb
        exact Int.ne_of_gt (Int.mul_pos ha0 hb0))
    simp [hmodab, hmoda, hdiva, hmodb, hdivb, hdivab]
  · simp only [hmodab, ↓reduceIte]
    split
    · rename_i hmoda
      split
      · rename_i hmodb
        exfalso
        apply hmodab
        have h1 := Int.mul_ediv_add_emod k (a : Int)
        have h2 := Int.mul_ediv_add_emod (k / (a : Int)) (b : Int)
        rw [hmoda, Int.add_zero] at h1
        rw [hmodb, Int.add_zero] at h2
        rw [← h1, ← h2, ← Int.mul_assoc]
        exact Int.mul_emod_right _ _
      · rfl
    · rfl

lemma laurentScale_comm {K : Type} [Field K] (a : Nat) (ha : 0 < a) (b : Nat) (hb : 0 < b)
    (f : LaurentSeries K) :
    laurentEq (laurentScale a ha (laurentScale b hb f))
      (laurentScale b hb (laurentScale a ha f)) := by
  refine laurentEq_trans (laurentScale_scale a ha b hb f) ?_
  have hcomm : a * b = b * a := Nat.mul_comm a b
  intro k
  have hk := laurentScale_scale b hb a ha f k
  simp only [laurentScale] at hk ⊢
  rw [← hcomm] at hk
  exact hk.symm

lemma laurentScale_cast {K : Type} [Field K] {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hab : a = b)
    (f : LaurentSeries K) :
    laurentEq (laurentScale a ha f) (laurentScale b hb f) := by
  subst hab
  exact laurentEq_refl _

lemma laurentScale_T {K : Type} [Field K] (n : Nat) (hn : 0 < n) (m : Int) :
    laurentEq (laurentScale n hn (laurentT (K := K) m)) (laurentT (K := K) ((n : Int) * m)) := by
  intro k
  simp only [laurentScale, laurentT]
  by_cases hkeq : k = (n : Int) * m
  · subst hkeq
    have hmod : ((n : Int) * m) % (n : Int) = 0 := Int.mul_emod_right _ _
    have hdiv : ((n : Int) * m) / (n : Int) = m := Int.mul_ediv_cancel_left _ (by omega)
    simp [hmod, hdiv]
  · simp only [hkeq, ↓reduceIte]
    split
    · rename_i hmod
      have hne : k / (n : Int) ≠ m := by
        intro heq
        have := Int.mul_ediv_add_emod k (n : Int)
        rw [hmod, Int.add_zero, heq] at this
        exact hkeq this.symm
      simp [hne]
    · rfl

/-! ### Part 1e: Puiseux Series, Roots, and Algebraicity -/

lemma puiseuxRel_refl {K : Type} [Field K] (p : PuiseuxRep K) : PuiseuxRel K p p :=
  laurentEq_refl _

lemma puiseuxRel_symm {K : Type} [Field K] {p q : PuiseuxRep K} (h : PuiseuxRel K p q) :
    PuiseuxRel K q p :=
  laurentEq_symm h

lemma puiseuxRel_trans {K : Type} [Field K] {p q r : PuiseuxRep K}
    (h1 : PuiseuxRel K p q) (h2 : PuiseuxRel K q r) : PuiseuxRel K p r := by
  have hs1 := laurentScale_congr r.deg r.deg_pos h1
  have hs2 := laurentScale_congr p.deg p.deg_pos h2
  have hmid : laurentEq (laurentScale q.deg q.deg_pos (laurentScale r.deg r.deg_pos p.series))
      (laurentScale q.deg q.deg_pos (laurentScale p.deg p.deg_pos r.series)) := by
    refine laurentEq_trans (laurentScale_comm q.deg q.deg_pos r.deg r.deg_pos p.series) ?_
    refine laurentEq_trans hs1 ?_
    refine laurentEq_trans (laurentScale_comm r.deg r.deg_pos p.deg p.deg_pos q.series) ?_
    refine laurentEq_trans hs2 ?_
    exact laurentScale_comm p.deg p.deg_pos q.deg q.deg_pos r.series
  exact laurentScale_inj q.deg q.deg_pos _ _ hmid

lemma puiseuxRel_scale_eq {K : Type} [Field K] {p1 p2 : PuiseuxRep K}
    (hp : PuiseuxRel K p1 p2) {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (heq : a * p1.deg = b * p2.deg) :
    laurentEq (laurentScale a ha p1.series) (laurentScale b hb p2.series) := by
  apply laurentScale_inj p2.deg p2.deg_pos
  refine laurentEq_trans (laurentScale_comm p2.deg p2.deg_pos a ha p1.series) ?_
  refine laurentEq_trans (laurentScale_congr a ha hp) ?_
  refine laurentEq_trans (laurentScale_scale a ha p1.deg p1.deg_pos p2.series) ?_
  refine laurentEq_trans (laurentScale_cast _ (Nat.mul_pos hb p2.deg_pos) heq p2.series) ?_
  refine laurentEq_trans (laurentEq_symm (laurentScale_scale b hb p2.deg p2.deg_pos p2.series)) ?_
  exact laurentScale_comm b hb p2.deg p2.deg_pos p2.series

lemma puiseuxAdd_congr {K : Type} [Field K] {p1 p2 q1 q2 : PuiseuxRep K}
    (hp : PuiseuxRel K p1 p2) (hq : PuiseuxRel K q1 q2) :
    PuiseuxRel K (puiseuxAdd p1 q1) (puiseuxAdd p2 q2) := by
  unfold PuiseuxRel puiseuxAdd
  simp only
  refine laurentEq_trans (laurentScale_add _ _ _ _) ?_
  refine laurentEq_trans ?_ (laurentEq_symm (laurentScale_add _ _ _ _))
  apply laurentAdd_congr
  · refine laurentEq_trans (laurentScale_scale _ _ _ _ _) ?_
    refine laurentEq_trans ?_ (laurentEq_symm (laurentScale_scale _ _ _ _ _))
    exact puiseuxRel_scale_eq hp _ _ (by ring)
  · refine laurentEq_trans (laurentScale_scale _ _ _ _ _) ?_
    refine laurentEq_trans ?_ (laurentEq_symm (laurentScale_scale _ _ _ _ _))
    exact puiseuxRel_scale_eq hq _ _ (by ring)

lemma puiseuxMul_congr {K : Type} [Field K] {p1 p2 q1 q2 : PuiseuxRep K}
    (hp : PuiseuxRel K p1 p2) (hq : PuiseuxRel K q1 q2) :
    PuiseuxRel K (puiseuxMul p1 q1) (puiseuxMul p2 q2) := by
  unfold PuiseuxRel puiseuxMul
  simp only
  refine laurentEq_trans (laurentScale_mul _ _ _ _) ?_
  refine laurentEq_trans ?_ (laurentEq_symm (laurentScale_mul _ _ _ _))
  apply laurentMul_congr
  · refine laurentEq_trans (laurentScale_scale _ _ _ _ _) ?_
    refine laurentEq_trans ?_ (laurentEq_symm (laurentScale_scale _ _ _ _ _))
    exact puiseuxRel_scale_eq hp _ _ (by ring)
  · refine laurentEq_trans (laurentScale_scale _ _ _ _ _) ?_
    refine laurentEq_trans ?_ (laurentEq_symm (laurentScale_scale _ _ _ _ _))
    exact puiseuxRel_scale_eq hq _ _ (by ring)

lemma puiseuxPow_root {K : Type} [Field K] (n : Nat) (hn : 0 < n) (m : Nat) :
    PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) m) ⟨n, hn, laurentT (m : Int)⟩ := by
  induction m with
  | zero =>
    unfold puiseuxPow puiseuxOne PuiseuxRel
    simp only
    intro k
    simp only [laurentScale, laurentOne, laurentT, Int.ofNat_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · split
      · rename_i hmod
        have hne : k / (n : Int) ≠ 0 := by
          intro hzero
          have := Int.mul_ediv_add_emod k (n : Int)
          rw [hmod, Int.add_zero, hzero] at this
          exact hk0 this.symm
        simp [hk0, hne]
      · simp [hk0]
  | succ m ih =>
    have hmul : PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) (m + 1))
        (puiseuxMul ⟨n, hn, laurentT (m : Int)⟩ (puiseuxRoot K n hn)) :=
      puiseuxMul_congr ih (puiseuxRel_refl _)
    refine puiseuxRel_trans hmul ?_
    unfold PuiseuxRel puiseuxMul puiseuxRoot
    simp only
    refine laurentEq_trans (laurentScale_congr n hn (laurentEq_symm (laurentScale_mul n hn _ _))) ?_
    refine laurentEq_trans (laurentScale_congr n hn (laurentScale_congr n hn (laurentMul_T (K := K) (m : Int) 1))) ?_
    refine laurentEq_trans (laurentScale_scale n hn n hn _) ?_
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by push_cast; rfl
    rw [hcast]
    exact laurentEq_refl _

lemma puiseuxPow_root_n {K : Type} [Field K] (n : Nat) (hn : 0 < n) :
    PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) n) (puiseuxX K) := by
  refine puiseuxRel_trans (puiseuxPow_root n hn n) ?_
  unfold PuiseuxRel puiseuxX
  simp only
  refine laurentEq_trans (laurentScale_one (laurentT (K := K) (n : Int))) ?_
  refine laurentEq_symm ?_
  have h1 : laurentEq (laurentScale n hn (laurentT (K := K) 1)) (laurentT (K := K) ((n : Int) * 1)) :=
    laurentScale_T n hn 1
  simpa [Int.mul_one] using h1

lemma puiseuxAdd_zero_right {K : Type} [Field K] (p : PuiseuxRep K) :
    PuiseuxRel K (puiseuxAdd p (puiseuxZero K)) p := by
  unfold PuiseuxRel puiseuxAdd puiseuxZero
  simp only [Nat.mul_one]
  apply laurentScale_congr p.deg p.deg_pos
  intro k
  simp [laurentAdd, laurentScale, laurentZero]

lemma puiseuxMul_zero_right {K : Type} [Field K] (p : PuiseuxRep K) :
    PuiseuxRel K (puiseuxMul p (puiseuxZero K)) (puiseuxZero K) := by
  unfold PuiseuxRel puiseuxMul puiseuxZero
  simp only
  have hz : laurentEq (laurentScale p.deg p.deg_pos (laurentZero K)) (laurentZero K) := by
    intro j; simp [laurentScale, laurentZero]
  have hmul := laurentEq_trans
    (laurentMul_congr (laurentEq_refl (laurentScale 1 Nat.zero_lt_one p.series)) hz)
    (laurentMul_zero_right (laurentScale 1 Nat.zero_lt_one p.series))
  refine laurentEq_trans (laurentScale_one _) (laurentEq_trans hmul ?_)
  intro k
  simp [laurentScale, laurentZero]

lemma puiseuxAdd_zero_left {K : Type} [Field K] (p : PuiseuxRep K) :
    PuiseuxRel K (puiseuxAdd (puiseuxZero K) p) p := by
  unfold PuiseuxRel puiseuxAdd puiseuxZero
  simp only [Nat.one_mul]
  apply laurentScale_congr p.deg p.deg_pos
  intro k
  simp [laurentAdd, laurentScale, laurentZero]

lemma puiseuxMul_comm {K : Type} [Field K] (p q : PuiseuxRep K) :
    PuiseuxRel K (puiseuxMul p q) (puiseuxMul q p) := by
  unfold PuiseuxRel puiseuxMul
  simp only
  refine laurentEq_trans (laurentScale_congr (q.deg * p.deg) _ (laurentMul_comm _ _)) ?_
  exact laurentScale_cast _ _ (Nat.mul_comm q.deg p.deg) _

lemma evalPoly_replicate {K : Type} [Field K] (p : PuiseuxRep K) (k : Nat) :
    PuiseuxRel K (evalPolyOverKX (List.replicate k [] ++ [[1]]) p) (puiseuxPow p k) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, evalPolyOverKX, puiseuxPow]
    have hmul0 : PuiseuxRel K (puiseuxMul p (puiseuxZero K)) (puiseuxZero K) := puiseuxMul_zero_right p
    have hadd0 := puiseuxAdd_congr (puiseuxRel_refl ⟨1, Nat.zero_lt_one, polyToLaurent ([1] : List K)⟩) hmul0
    have hadd1 := puiseuxAdd_zero_right ⟨1, Nat.zero_lt_one, polyToLaurent ([1] : List K)⟩
    refine puiseuxRel_trans (puiseuxRel_trans hadd0 hadd1) ?_
    unfold PuiseuxRel puiseuxOne
    simp only
    apply laurentScale_congr 1 Nat.zero_lt_one
    intro j
    by_cases hj : j = 0
    · subst hj; simp [polyToLaurent, laurentOne]
    · by_cases hjneg : j < 0
      · simp [polyToLaurent, hjneg, laurentOne, hj]
      · have hge1 : 1 ≤ j.toNat := by omega
        have hnone : ([1] : List K)[j.toNat]? = none := List.getElem?_eq_none (by simpa using hge1)
        simp [polyToLaurent, hjneg, hnone, laurentOne, hj]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    unfold evalPolyOverKX
    have h0 : PuiseuxRel K ⟨1, Nat.zero_lt_one, polyToLaurent ([] : List K)⟩ (puiseuxZero K) := by
      unfold PuiseuxRel puiseuxZero
      intro j
      by_cases hj : j < 0
      · simp [laurentScale, polyToLaurent, laurentZero]
      · simp [laurentScale, polyToLaurent, laurentZero]
    have hstep := puiseuxAdd_congr h0 (puiseuxMul_congr (puiseuxRel_refl p) ih)
    refine puiseuxRel_trans hstep ?_
    refine puiseuxRel_trans (puiseuxAdd_zero_left _) ?_
    exact puiseuxMul_comm p (puiseuxPow p k)

lemma puiseuxRoot_isAlgOverRat {K : Type} [Field K] (n : Nat) (hn : 0 < n) :
    IsAlgOverRat K (puiseuxRoot K n hn) := by
  let P : List (List K) := [0, -1] :: (List.replicate (n - 1) [] ++ [[1]])
  refine ⟨P, ?_, ?_⟩
  · refine ⟨[1], ?_, 1, ?_, one_ne_zero⟩
    · simp [P]
    · simp
  · unfold evalPolyOverKX
    have hrep := evalPoly_replicate (puiseuxRoot K n hn) (n - 1)
    have hmul : PuiseuxRel K
        (puiseuxMul (puiseuxRoot K n hn) (evalPolyOverKX (List.replicate (n - 1) [] ++ [[1]]) (puiseuxRoot K n hn)))
        (puiseuxX K) := by
      have h1 := puiseuxMul_congr (puiseuxRel_refl (puiseuxRoot K n hn)) hrep
      have h2 := puiseuxMul_comm (puiseuxRoot K n hn) (puiseuxPow (puiseuxRoot K n hn) (n - 1))
      have hn_eq : n - 1 + 1 = n := by omega
      have h3 : PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) (n - 1 + 1)) (puiseuxX K) := by
        rw [hn_eq]
        exact puiseuxPow_root_n n hn
      exact puiseuxRel_trans (puiseuxRel_trans h1 h2) h3
    have hadd := puiseuxAdd_congr (puiseuxRel_refl ⟨1, Nat.zero_lt_one, polyToLaurent ([0, -1] : List K)⟩) hmul
    refine puiseuxRel_trans hadd ?_
    unfold PuiseuxRel puiseuxAdd puiseuxX puiseuxZero
    simp only
    intro k
    simp only [laurentScale, laurentAdd, Nat.mul_one, Int.ofNat_one, Int.emod_one, ↓reduceIte,
      Int.ediv_one, laurentZero]
    by_cases hkneg : k < 0
    · have hne1 : k ≠ 1 := by omega
      simp [polyToLaurent, hkneg, laurentT, hne1]
    · by_cases hk0 : k = 0
      · subst hk0; simp [polyToLaurent, laurentT]
      · by_cases hk1 : k = 1
        · subst hk1; simp [polyToLaurent, laurentT]
        · have hge2 : 2 ≤ k.toNat := by omega
          have hnone : ([0, -1] : List K)[k.toNat]? = none := List.getElem?_eq_none (by simpa using hge2)
          simp [polyToLaurent, hkneg, hnone, laurentT, hk1]

lemma puiseuxRoot_not_in_laurent {K : Type} [Field K] (n : Nat) (hn : 2 ≤ n) :
    ¬ ∃ f : LaurentSeries K,
      PuiseuxRel K (puiseuxRoot K n (Nat.lt_of_lt_of_le (by decide) hn)) ⟨1, Nat.zero_lt_one, f⟩ := by
  rintro ⟨f, hf⟩
  have h1 := hf 1
  simp only [puiseuxRoot, laurentScale, laurentT] at h1
  have hmod : (1 : Int) % (n : Int) ≠ 0 := by
    intro hzero
    have hdvd : (n : Int) ∣ 1 := Int.dvd_of_emod_eq_zero hzero
    have hle : (n : Int) ≤ 1 := Int.le_of_dvd (by decide) hdvd
    omega
  simp [hmod] at h1

/-! ### Part 2: Local Kummer/Puiseux Galois Group -/

lemma kummerAut_add {K : Type} [Field K] (ζ : K) (f g : LaurentSeries K) :
    laurentEq (kummerAut ζ (laurentAdd f g)) (laurentAdd (kummerAut ζ f) (kummerAut ζ g)) := by
  intro k
  simp [kummerAut, laurentAdd, mul_add]

lemma kummerAut_mul {K : Type} [Field K] (ζ : K) (hζ : ζ ≠ 0) (f g : LaurentSeries K) :
    laurentEq (kummerAut ζ (laurentMul f g)) (laurentMul (kummerAut ζ f) (kummerAut ζ g)) := by
  intro k
  change ζ ^ k * mulSum f g f.bound g.bound k =
    mulSum (kummerAut ζ f) (kummerAut ζ g) f.bound g.bound k
  unfold mulSum
  split
  · simp
  · rw [← finSum_mul_left]
    apply finSum_congr
    intro j _
    simp only [kummerAut]
    have hexp : ζ ^ k = ζ ^ (f.bound + (j : Int)) * ζ ^ (k - (f.bound + (j : Int))) := by
      rw [← zpow_add₀ hζ]
      congr 1
      omega
    rw [hexp]
    ring

lemma kummerAut_inv_left {K : Type} [Field K] (ζ : K) (hζ : ζ ≠ 0) (f : LaurentSeries K) :
    laurentEq (kummerAut ζ (kummerAut ζ⁻¹ f)) f := by
  intro k
  simp only [kummerAut]
  rw [inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hζ), one_mul]

lemma kummerAut_inv_right {K : Type} [Field K] (ζ : K) (hζ : ζ ≠ 0) (f : LaurentSeries K) :
    laurentEq (kummerAut ζ⁻¹ (kummerAut ζ f)) f := by
  intro k
  simp only [kummerAut]
  rw [inv_zpow, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero k hζ), one_mul]

lemma kummerAut_faithful {K : Type} [Field K] (n : Nat) (ζ : K) (hζ : IsPrimitiveRoot n ζ)
    (a b : Fin n) :
    laurentEq (kummerAut (ζ ^ a.val) (laurentT 1)) (kummerAut (ζ ^ b.val) (laurentT 1)) ↔ a = b := by
  constructor
  · intro h
    have h1 := h 1
    simp only [kummerAut, laurentT, ↓reduceIte, zpow_one, mul_one] at h1
    have hne : ζ ≠ 0 := by
      intro hz
      have hpow : ζ ^ n = 0 := by rw [hz]; exact zero_pow (Nat.ne_of_gt hζ.1)
      rw [hζ.2.1] at hpow
      exact one_ne_zero hpow
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have hsub : ζ ^ b.val = ζ ^ a.val * ζ ^ (b.val - a.val) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      rw [hsub] at h1
      have hone : ζ ^ (b.val - a.val) = 1 :=
        mul_left_cancel₀ (pow_ne_zero a.val hne) (by rw [← h1, mul_one])
      exact absurd hone (hζ.2.2 (b.val - a.val) (Nat.sub_pos_of_lt hlt) (by omega))
    · exact Fin.ext heq
    · have hsub : ζ ^ a.val = ζ ^ b.val * ζ ^ (a.val - b.val) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
      rw [hsub] at h1
      have hone : ζ ^ (a.val - b.val) = 1 :=
        mul_left_cancel₀ (pow_ne_zero b.val hne) (by rw [h1, mul_one])
      exact absurd hone (hζ.2.2 (a.val - b.val) (Nat.sub_pos_of_lt hgt) (by omega))
  · intro h
    subst h
    exact laurentEq_refl _

lemma kummerAut_fixed {K : Type} [Field K] (n : Nat) (hn : 0 < n) (ζ : K)
    (hζ : IsPrimitiveRoot n ζ) (f : LaurentSeries K) :
    laurentEq (kummerAut ζ f) f ↔ ∃ g : LaurentSeries K, laurentEq f (laurentScale n hn g) := by
  have hne : ζ ≠ 0 := by
    intro hz
    have hpow : ζ ^ n = 0 := by rw [hz]; exact zero_pow (Nat.ne_of_gt hζ.1)
    rw [hζ.2.1] at hpow
    exact one_ne_zero hpow
  constructor
  · intro hfix
    have hmod_zero : ∀ k : Int, f.coeff k ≠ 0 → k % (n : Int) = 0 := by
      intro k hk
      have hfk := hfix k
      simp only [kummerAut] at hfk
      have hzk : ζ ^ k = 1 := mul_right_cancel₀ hk (by rw [hfk, one_mul])
      set r := (k % (n : Int)).toNat
      have hn_pos : (0 : Int) < (n : Int) := Int.ofNat_lt.mpr hn
      have hmod_nonneg : 0 ≤ k % (n : Int) := Int.emod_nonneg k (Int.ne_of_gt hn_pos)
      have hmod_lt : k % (n : Int) < (n : Int) := Int.emod_lt_of_pos k hn_pos
      have hr_lt : r < n := by omega
      have hkr : (r : Int) = k - (n : Int) * (k / (n : Int)) := by
        have := Int.mul_ediv_add_emod k (n : Int)
        omega
      have hzr : ζ ^ r = 1 := by
        calc ζ ^ r
            = ζ ^ (r : Int) := (zpow_natCast ζ r).symm
          _ = ζ ^ (k + (-((n : Int) * (k / (n : Int))))) := by rw [hkr, Int.sub_eq_add_neg]
          _ = ζ ^ k * ζ ^ (-((n : Int) * (k / (n : Int)))) := zpow_add₀ hne _ _
          _ = 1 * (ζ ^ ((n : Int) * (k / (n : Int))))⁻¹ := by rw [hzk, zpow_neg]
          _ = (((ζ ^ (n : Int)) ^ (k / (n : Int))))⁻¹ := by rw [one_mul, zpow_mul]
          _ = (((ζ ^ n) ^ (k / (n : Int))))⁻¹ := by rw [zpow_natCast]
          _ = 1 := by rw [hζ.2.1, one_zpow, inv_one]
      by_cases hr0 : r = 0
      · omega
      · exact absurd hzr (hζ.2.2 r (Nat.pos_of_ne_zero hr0) hr_lt)
    let g : LaurentSeries K :=
      { coeff := fun j => f.coeff ((n : Int) * j)
        bound := f.bound / (n : Int)
        zero_lt := fun j hj => by
          apply f.zero_lt
          have h1 : j + 1 ≤ f.bound / (n : Int) := by omega
          have h2 : (n : Int) * (j + 1) ≤ (n : Int) * (f.bound / (n : Int)) :=
            Int.mul_le_mul_of_nonneg_left h1 (by omega)
          have h3 : (n : Int) * (f.bound / (n : Int)) ≤ f.bound := by
            have := Int.mul_ediv_add_emod f.bound (n : Int)
            have hmod : 0 ≤ f.bound % (n : Int) := Int.emod_nonneg _ (by omega)
            omega
          have h4 : (n : Int) * (j + 1) = (n : Int) * j + (n : Int) := by ring
          omega }
    refine ⟨g, fun k => ?_⟩
    simp only [laurentScale]
    by_cases hmod : k % (n : Int) = 0
    · simp only [hmod, ↓reduceIte, g]
      have hkeq : (n : Int) * (k / (n : Int)) = k := by
        have := Int.mul_ediv_add_emod k (n : Int)
        omega
      rw [hkeq]
    · simp only [hmod, ↓reduceIte]
      by_contra hc
      exact hmod (hmod_zero k hc)
  · rintro ⟨g, hg⟩ k
    simp only [kummerAut]
    rw [hg k]
    simp only [laurentScale]
    split
    · rename_i hmod
      have hkeq : k = (n : Int) * (k / (n : Int)) := by
        have := Int.mul_ediv_add_emod k (n : Int)
        omega
      have hzk : ζ ^ k = 1 := by
        calc ζ ^ k
            = ζ ^ ((n : Int) * (k / (n : Int))) := congrArg (ζ ^ ·) hkeq
          _ = (ζ ^ (n : Int)) ^ (k / (n : Int)) := zpow_mul ζ _ _
          _ = (ζ ^ n) ^ (k / (n : Int)) := by rw [zpow_natCast]
          _ = 1 := by rw [hζ.2.1, one_zpow]
      rw [hzk, one_mul]
    · rw [mul_zero]

/-! ### Part 3, 4, 5: FreeGrp, ProfiniteCompletion, Branch-Locus, Inverse Galois -/

lemma freeGen_inv {I : Type} (x : I) :
    (freeGen x)⁻¹ = Quot.mk (FreeStep I) [Sum.inr x] := by
  apply inv_eq_of_mul_eq_one_left
  change Quot.mk (FreeStep I) ([Sum.inr x] ++ [Sum.inl x]) = Quot.mk (FreeStep I) []
  exact Quot.sound (FreeStep.cancelRL [] [] x)

lemma freeLift_gen {I G : Type} [Group G] (f : I → G) (x : I) :
    freeLift f (freeGen x) = f x := by
  change evalWord f [Sum.inl x] = f x
  simp [evalWord]

lemma freeLift_unique {I G : Type} [Group G] (f : I → G) (φ : FreeGrp I →* G)
    (h : ∀ x : I, φ (freeGen x) = f x) : φ = freeLift f := by
  ext a
  refine Quot.inductionOn a (fun u => ?_)
  induction u with
  | nil =>
    change φ 1 = freeLift f 1
    rw [φ.map_one, (freeLift f).map_one]
  | cons c t ih =>
    let q : FreeGrp I := Quot.mk (FreeStep I) t
    cases c with
    | inl x =>
      have hsplit : (Quot.mk (FreeStep I) (Sum.inl x :: t) : FreeGrp I) = freeGen x * q := rfl
      rw [hsplit, φ.map_mul, (freeLift f).map_mul, h x, freeLift_gen f x, ih]
    | inr x =>
      have hsplit : (Quot.mk (FreeStep I) (Sum.inr x :: t) : FreeGrp I) = (freeGen x)⁻¹ * q := by
        rw [freeGen_inv x]
        rfl
      rw [hsplit, φ.map_mul, φ.map_inv, (freeLift f).map_mul, (freeLift f).map_inv,
        h x, freeLift_gen f x, ih]

lemma freeForget_surj {I J : Type} (p : I → Option J) (ι : J → I)
    (hsec : ∀ j : J, p (ι j) = some j) (y : FreeGrp J) :
    ∃ x : FreeGrp I, freeForget p x = y := by
  let ψ : FreeGrp J →* FreeGrp I := freeLift (fun j => freeGen (ι j))
  have hcomp : (freeForget p).comp ψ = MonoidHom.id (FreeGrp J) := by
    have h1 := freeLift_unique (fun j => freeGen j) ((freeForget p).comp ψ) (fun j => by
      simp [ψ, freeLift_gen, freeForget, hsec j])
    have h2 := freeLift_unique (fun j => freeGen j) (MonoidHom.id (FreeGrp J)) (fun _ => rfl)
    exact h1.trans h2.symm
  refine ⟨ψ y, ?_⟩
  exact DFunLike.congr_fun hcomp y

lemma freeForget_comp {I J L : Type} (p : I → Option J) (q : J → Option L) :
    freeForget (fun x => (p x).bind q) = (freeForget q).comp (freeForget p) := by
  symm
  apply freeLift_unique
  intro x
  simp only [MonoidHom.comp_apply, freeForget, freeLift_gen]
  cases hx : p x with
  | none => simp
  | some j => simp [freeLift_gen]

lemma inverseGalois {I : Type} (m : Nat) [Group (FinCarrier m)]
    (p : I → Option (FinCarrier m)) (ι : FinCarrier m → I)
    (hsec : ∀ j : FinCarrier m, p (ι j) = some j) :
    (∃ φ : FreeGrp I →* FinCarrier m, ∀ y : FinCarrier m, ∃ x : FreeGrp I, φ x = y) ∧
    (∃ Φ : ProfiniteCompletion (FreeGrp I) →* FinCarrier m,
      ∀ y : FinCarrier m, ∃ x : ProfiniteCompletion (FreeGrp I), Φ x = y) := by
  let f : I → FinCarrier m := fun x => match p x with | some j => j | none => 1
  let φ : FreeGrp I →* FinCarrier m := freeLift f
  refine ⟨⟨φ, fun y => ⟨freeGen (ι y), ?_⟩⟩, ⟨profiniteEval m φ, fun y => ⟨toProfinite (FreeGrp I) (freeGen (ι y)), ?_⟩⟩⟩
  · simp [φ, f, freeLift_gen, hsec y]
  · simp [profiniteEval, toProfinite, φ, f, freeLift_gen, hsec y]

/-! ### Part 6: Non-Abelianness, Abelianness of F_hat(Unit), and Rank Invariance -/

def s3MulFin (a b : Fin 6) : Fin 6 :=
  let a1 := a.val / 2
  let a2 := a.val % 2
  let b1 := b.val / 2
  let b2 := b.val % 2
  let c1 := if a2 = 0 then (a1 + b1) % 3 else (a1 + (3 - b1)) % 3
  let c2 := (a2 + b2) % 2
  have hc1 : c1 < 3 := by
    dsimp [c1]
    split <;> exact Nat.mod_lt _ (by decide)
  have hc2 : c2 < 2 := Nat.mod_lt _ (by decide)
  ⟨2 * c1 + c2, by omega⟩

def s3InvFin (a : Fin 6) : Fin 6 :=
  if a.val % 2 = 0 then ⟨2 * ((3 - a.val / 2) % 3), by omega⟩ else a

lemma s3_assoc : ∀ a b c : Fin 6, s3MulFin (s3MulFin a b) c = s3MulFin a (s3MulFin b c) := by
  decide

lemma s3_one_mul : ∀ a : Fin 6, s3MulFin ⟨0, by decide⟩ a = a := by
  decide

lemma s3_mul_one : ∀ a : Fin 6, s3MulFin a ⟨0, by decide⟩ = a := by
  decide

lemma s3_inv_mul : ∀ a : Fin 6, s3MulFin (s3InvFin a) a = ⟨0, by decide⟩ := by
  decide

lemma s3_noncomm : s3MulFin ⟨1, by decide⟩ ⟨2, by decide⟩ ≠ s3MulFin ⟨2, by decide⟩ ⟨1, by decide⟩ := by
  decide

def s3Group : Group (FinCarrier 6) where
  mul a b := ⟨s3MulFin a.val b.val⟩
  one := ⟨⟨0, by decide⟩⟩
  inv a := ⟨s3InvFin a.val⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    exact congrArg FinCarrier.mk (s3_assoc _ _ _)
  one_mul a := by
    cases a
    exact congrArg FinCarrier.mk (s3_one_mul _)
  mul_one a := by
    cases a
    exact congrArg FinCarrier.mk (s3_mul_one _)
  inv_mul_cancel a := by
    cases a
    exact congrArg FinCarrier.mk (s3_inv_mul _)

def cycGroup (k : Nat) (hk : 0 < k) : Group (FinCarrier k) where
  mul a b := ⟨⟨(a.val.val + b.val.val) % k, Nat.mod_lt _ hk⟩⟩
  one := ⟨⟨0, hk⟩⟩
  inv a := ⟨⟨(k - a.val.val) % k, Nat.mod_lt _ hk⟩⟩
  mul_assoc a b c := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases c with | mk vc =>
    apply congrArg FinCarrier.mk
    apply Fin.ext
    change ((va.val + vb.val) % k + vc.val) % k = (va.val + (vb.val + vc.val) % k) % k
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    cases a with | mk va =>
    apply congrArg FinCarrier.mk
    apply Fin.ext
    change (0 + va.val) % k = va.val
    simp [Nat.mod_eq_of_lt va.isLt]
  mul_one a := by
    cases a with | mk va =>
    apply congrArg FinCarrier.mk
    apply Fin.ext
    change (va.val + 0) % k = va.val
    simp [Nat.mod_eq_of_lt va.isLt]
  inv_mul_cancel a := by
    cases a with | mk va =>
    apply congrArg FinCarrier.mk
    apply Fin.ext
    change ((k - va.val) % k + va.val) % k = 0
    have hlt := va.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mod_self]

def unitCount : List (Unit ⊕ Unit) → Int
  | [] => 0
  | Sum.inl () :: t => 1 + unitCount t
  | Sum.inr () :: t => -1 + unitCount t

lemma freeGrp_unit_eq_zpow (u : List (Unit ⊕ Unit)) :
    Quot.mk (FreeStep Unit) u = (freeGen ()) ^ (unitCount u) := by
  induction u with
  | nil =>
    change (1 : FreeGrp Unit) = (freeGen ()) ^ (0 : Int)
    rw [zpow_zero]
  | cons c t ih =>
    let q : FreeGrp Unit := Quot.mk (FreeStep Unit) t
    have ih' : q = (freeGen ()) ^ (unitCount t) := ih
    cases c with
    | inl x =>
      cases x
      have hsplit : (Quot.mk (FreeStep Unit) (Sum.inl () :: t) : FreeGrp Unit) =
          freeGen () * q := rfl
      rw [hsplit, ih', unitCount, zpow_add, zpow_one]
    | inr x =>
      cases x
      have hsplit : (Quot.mk (FreeStep Unit) (Sum.inr () :: t) : FreeGrp Unit) =
          (freeGen ())⁻¹ * q := by
        rw [freeGen_inv ()]
        rfl
      rw [hsplit, ih', unitCount, zpow_add, zpow_neg_one]

lemma freeGrp_unit_abelian (a b : FreeGrp Unit) : a * b = b * a := by
  refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => ?_))
  rw [freeGrp_unit_eq_zpow u, freeGrp_unit_eq_zpow v]
  rw [← zpow_add, Int.add_comm, zpow_add]

lemma profinite_unit_abelian (x y : ProfiniteCompletion (FreeGrp Unit)) : x * y = y * x := by
  cases x with | mk px cx =>
  cases y with | mk py cy =>
  change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
  congr 1
  funext m inst φ
  let _ : Group (FinCarrier m) := inst
  let _ : Fintype (FinCarrier m) :=
    Fintype.ofEquiv (Fin m) ⟨FinCarrier.mk, FinCarrier.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩
  let g : FinCarrier m := φ (freeGen ())
  have hcard : Fintype.card (FinCarrier m) < Fintype.card (Fin (m + 1)) := by
    have hc : Fintype.card (FinCarrier m) = m := by
      rw [Fintype.card_congr ⟨FinCarrier.val, FinCarrier.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩,
        Fintype.card_fin]
    rw [hc, Fintype.card_fin]
    exact Nat.lt_succ_self m
  obtain ⟨i, j, hij, hpow⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (m + 1) => g ^ i.val) hcard
  have hex : ∃ d : Nat, 0 < d ∧ g ^ d = 1 := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, ?_⟩
      apply mul_left_cancel (a := g ^ i.val)
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt), mul_one, hpow]
    · refine ⟨i.val - j.val, Nat.sub_pos_of_lt hgt, ?_⟩
      apply mul_left_cancel (a := g ^ j.val)
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt), mul_one, hpow]
  classical
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ g ^ k = 1 := Nat.find_spec hex
  have hk : 0 < k := hk_spec.1
  have hgk : g ^ k = 1 := hk_spec.2
  let cyc : Group (FinCarrier k) := cycGroup k hk
  let ψ : @MonoidHom (FinCarrier k) (FinCarrier m) cyc.toMulOneClass.toMulOne inst.toMulOneClass.toMulOne :=
    { toFun := fun a => g ^ a.val.val
      map_one' := pow_zero g
      map_mul' := fun a b => by
        change g ^ ((a.val.val + b.val.val) % k) = g ^ a.val.val * g ^ b.val.val
        have hdiv := Nat.div_add_mod (a.val.val + b.val.val) k
        have hpow_mul : g ^ (k * ((a.val.val + b.val.val) / k)) = 1 := by
          rw [pow_mul, hgk, one_pow]
        calc g ^ ((a.val.val + b.val.val) % k)
            = 1 * g ^ ((a.val.val + b.val.val) % k) := (one_mul _).symm
          _ = g ^ (k * ((a.val.val + b.val.val) / k)) * g ^ ((a.val.val + b.val.val) % k) := by
                rw [hpow_mul]
          _ = g ^ (k * ((a.val.val + b.val.val) / k) + (a.val.val + b.val.val) % k) :=
                (pow_add g _ _).symm
          _ = g ^ (a.val.val + b.val.val) := by rw [hdiv]
          _ = g ^ a.val.val * g ^ b.val.val := pow_add g _ _ }
  let φ₀ : @MonoidHom (FreeGrp Unit) (FinCarrier k) _ cyc.toMulOneClass.toMulOne :=
    @freeLift Unit (FinCarrier k) cyc (fun _ => ⟨⟨1 % k, Nat.mod_lt _ hk⟩⟩)
  have hcomp : @MonoidHom.comp (FreeGrp Unit) (FinCarrier k) (FinCarrier m) _ _ _ ψ φ₀ = φ := by
    have h1 : @MonoidHom.comp (FreeGrp Unit) (FinCarrier k) (FinCarrier m) _ _ _ ψ φ₀ =
        @freeLift Unit (FinCarrier m) inst (fun _ => g) := by
      apply @freeLift_unique Unit (FinCarrier m) inst (fun _ => g)
      intro u
      cases u
      change ψ (φ₀ (freeGen ())) = g
      have hgen : φ₀ (freeGen ()) = ⟨⟨1 % k, Nat.mod_lt _ hk⟩⟩ :=
        @freeLift_gen Unit (FinCarrier k) cyc (fun _ => ⟨⟨1 % k, Nat.mod_lt _ hk⟩⟩) ()
      rw [hgen]
      change g ^ (1 % k) = g
      by_cases hk1 : k = 1
      · rw [hk1]
        simp only [Nat.mod_one, pow_zero]
        rw [hk1, pow_one] at hgk
        exact hgk.symm
      · have hkgt : 1 < k := by omega
        rw [Nat.mod_eq_of_lt hkgt, pow_one]
    have h2 : φ = @freeLift Unit (FinCarrier m) inst (fun _ => g) := by
      apply @freeLift_unique Unit (FinCarrier m) inst (fun _ => g)
      intro u
      cases u
      rfl
    exact h1.trans h2.symm
  have hx := cx φ₀ ψ
  have hy := cy φ₀ ψ
  rw [hcomp] at hx hy
  change px m φ * py m φ = py m φ * px m φ
  rw [hx, hy]
  have hcomm : @HMul.hMul (FinCarrier k) (FinCarrier k) (FinCarrier k) (@instHMul (FinCarrier k) cyc.toMul)
      (px k φ₀) (py k φ₀) =
      @HMul.hMul (FinCarrier k) (FinCarrier k) (FinCarrier k) (@instHMul (FinCarrier k) cyc.toMul)
      (py k φ₀) (px k φ₀) := by
    cases px k φ₀; cases py k φ₀
    apply congrArg FinCarrier.mk
    apply Fin.ext
    change (_ + _) % k = (_ + _) % k
    rw [Nat.add_comm]
  calc ψ (px k φ₀) * ψ (py k φ₀)
      = ψ (@HMul.hMul (FinCarrier k) (FinCarrier k) (FinCarrier k) (@instHMul (FinCarrier k) cyc.toMul) (px k φ₀) (py k φ₀)) :=
          (ψ.map_mul _ _).symm
    _ = ψ (@HMul.hMul (FinCarrier k) (FinCarrier k) (FinCarrier k) (@instHMul (FinCarrier k) cyc.toMul) (py k φ₀) (px k φ₀)) := by
          rw [hcomm]
    _ = ψ (py k φ₀) * ψ (px k φ₀) := ψ.map_mul _ _

lemma nonabelian_of_ne {I : Type} [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    (∃ a b : FreeGrp I, a * b ≠ b * a) ∧
    (∃ a b : ProfiniteCompletion (FreeGrp I), a * b ≠ b * a) ∧
    ¬ GrpIso (ProfiniteCompletion (FreeGrp I)) (ProfiniteCompletion (FreeGrp Unit)) := by
  let g6 : Group (FinCarrier 6) := s3Group
  let f : I → FinCarrier 6 := fun i =>
    if i = x then ⟨⟨1, by decide⟩⟩ else ⟨⟨2, by decide⟩⟩
  let φ : @MonoidHom (FreeGrp I) (FinCarrier 6) _ g6.toMulOneClass.toMulOne :=
    @freeLift I (FinCarrier 6) g6 f
  have hne6 : φ (freeGen x * freeGen y) ≠ φ (freeGen y * freeGen x) := by
    rw [φ.map_mul, φ.map_mul]
    have hfx : φ (freeGen x) = ⟨⟨1, by decide⟩⟩ := by
      rw [show φ (freeGen x) = f x from @freeLift_gen I (FinCarrier 6) g6 f x]
      simp [f]
    have hfy : φ (freeGen y) = ⟨⟨2, by decide⟩⟩ := by
      have hyx : y ≠ x := Ne.symm hxy
      rw [show φ (freeGen y) = f y from @freeLift_gen I (FinCarrier 6) g6 f y]
      simp [f, hyx]
    rw [hfx, hfy]
    intro heq
    apply s3_noncomm
    exact congrArg FinCarrier.val heq
  have h1 : freeGen x * freeGen y ≠ freeGen y * freeGen x := by
    intro heq
    exact hne6 (congrArg φ heq)
  have h2 : toProfinite (FreeGrp I) (freeGen x) * toProfinite (FreeGrp I) (freeGen y) ≠
      toProfinite (FreeGrp I) (freeGen y) * toProfinite (FreeGrp I) (freeGen x) := by
    intro heq
    have heval := congrArg (@profiniteEval (FreeGrp I) _ 6 g6 φ) heq
    rw [← (toProfinite (FreeGrp I)).map_mul, ← (toProfinite (FreeGrp I)).map_mul] at heval
    exact hne6 heval
  refine ⟨⟨freeGen x, freeGen y, h1⟩, ⟨toProfinite (FreeGrp I) (freeGen x), toProfinite (FreeGrp I) (freeGen y), h2⟩, ?_⟩
  rintro ⟨ψ, hinj, _⟩
  apply h2
  apply hinj
  rw [ψ.map_mul, ψ.map_mul]
  exact profinite_unit_abelian _ _

lemma two_pow_inj (m n : Nat) (h : 2 ^ m = 2 ^ n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.pow_succ] at h
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      omega
  | succ m ih =>
    cases n with
    | zero =>
      simp [Nat.pow_succ] at h
    | succ n =>
      simp only [Nat.pow_succ] at h
      have hmn : 2 ^ m = 2 ^ n := by omega
      exact congrArg Nat.succ (ih n hmn)

lemma freeGrp_rank_invariant (m n : Nat) (hmn : m ≠ n) :
    ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)) := by
  rintro ⟨φ, hinj, hsurj⟩
  classical
  let φ_invFun : FreeGrp (Fin n) → FreeGrp (Fin m) := fun y => Classical.choose (hsurj y)
  have hinv_spec : ∀ y, φ (φ_invFun y) = y := fun y => Classical.choose_spec (hsurj y)
  let φ_inv : FreeGrp (Fin n) →* FreeGrp (Fin m) :=
    { toFun := φ_invFun
      map_one' := by
        apply hinj
        rw [hinv_spec, φ.map_one]
      map_mul' := fun a b => by
        apply hinj
        rw [hinv_spec, φ.map_mul, hinv_spec, hinv_spec] }
  have hleft : ∀ x, φ_inv (φ x) = x := fun x => hinj _ _ (hinv_spec (φ x))
  let g2 : Group (FinCarrier 2) := cycGroup 2 (by decide)
  let toHom : (Fin n → FinCarrier 2) → (Fin m → FinCarrier 2) :=
    fun f i => (@freeLift (Fin n) (FinCarrier 2) g2 f) (φ (freeGen i))
  let fromHom : (Fin m → FinCarrier 2) → (Fin n → FinCarrier 2) :=
    fun f j => (@freeLift (Fin m) (FinCarrier 2) g2 f) (φ_inv (freeGen j))
  have e : (Fin n → FinCarrier 2) ≃ (Fin m → FinCarrier 2) :=
    { toFun := toHom
      invFun := fromHom
      left_inv := fun f => by
        funext j
        have hcomp : @MonoidHom.comp (FreeGrp (Fin m)) (FreeGrp (Fin n)) (FinCarrier 2) _ _ g2.toMulOneClass.toMulOne
            (@freeLift (Fin n) (FinCarrier 2) g2 f) φ =
            @freeLift (Fin m) (FinCarrier 2) g2 (toHom f) := by
          apply @freeLift_unique (Fin m) (FinCarrier 2) g2 (toHom f)
          intro i
          rfl
        change (@freeLift (Fin m) (FinCarrier 2) g2 (toHom f)) (φ_inv (freeGen j)) = f j
        rw [← hcomp, MonoidHom.comp_apply,
          show φ (φ_inv (freeGen j)) = freeGen j from hinv_spec (freeGen j)]
        exact @freeLift_gen (Fin n) (FinCarrier 2) g2 f j
      right_inv := fun f => by
        funext i
        have hcomp : @MonoidHom.comp (FreeGrp (Fin n)) (FreeGrp (Fin m)) (FinCarrier 2) _ _ g2.toMulOneClass.toMulOne
            (@freeLift (Fin m) (FinCarrier 2) g2 f) φ_inv =
            @freeLift (Fin n) (FinCarrier 2) g2 (fromHom f) := by
          apply @freeLift_unique (Fin n) (FinCarrier 2) g2 (fromHom f)
          intro j
          rfl
        change (@freeLift (Fin n) (FinCarrier 2) g2 (fromHom f)) (φ (freeGen i)) = f i
        rw [← hcomp, MonoidHom.comp_apply,
          show φ_inv (φ (freeGen i)) = freeGen i from hleft (freeGen i)]
        exact @freeLift_gen (Fin m) (FinCarrier 2) g2 f i }
  let _ : Fintype (FinCarrier 2) :=
    Fintype.ofEquiv (Fin 2) ⟨FinCarrier.mk, FinCarrier.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩
  have hc2 : Fintype.card (FinCarrier 2) = 2 := by
    rw [Fintype.card_congr ⟨FinCarrier.val, FinCarrier.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩,
      Fintype.card_fin]
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hc2] at hcard
  exact hmn (two_pow_inj n m hcard).symm

end OMA.P_mo_206362

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_206362.laurent_inv
    · intro n hn
      refine ⟨OMA.P_mo_206362.laurentScale_inj n hn,
        OMA.P_mo_206362.laurentScale_add n hn,
        OMA.P_mo_206362.laurentScale_mul n hn⟩
    · intro n hn
      exact ⟨OMA.P_mo_206362.puiseuxPow_root_n n hn,
        OMA.P_mo_206362.puiseuxRoot_isAlgOverRat n hn⟩
    · exact OMA.P_mo_206362.puiseuxRoot_not_in_laurent
  · intro K _ n hn ζ hζ
    have hne : ζ ≠ 0 := by
      intro hz
      have hpow : ζ ^ n = 0 := by rw [hz]; exact zero_pow (Nat.ne_of_gt hζ.1)
      rw [hζ.2.1] at hpow
      exact one_ne_zero hpow
    refine ⟨fun f g => ⟨OMA.P_mo_206362.kummerAut_add ζ f g,
        OMA.P_mo_206362.kummerAut_mul ζ hne f g⟩,
      fun f => ⟨OMA.P_mo_206362.kummerAut_inv_left ζ hne f,
        OMA.P_mo_206362.kummerAut_inv_right ζ hne f⟩,
      OMA.P_mo_206362.kummerAut_faithful n ζ hζ,
      OMA.P_mo_206362.kummerAut_fixed n hn ζ hζ⟩
  · refine ⟨fun I G _ f => ⟨OMA.P_mo_206362.freeLift_gen f,
        OMA.P_mo_206362.freeLift_unique f⟩, ?_⟩
    intro I m _ f x
    exact OMA.P_mo_206362.freeLift_gen f x
  · exact ⟨fun I J p ι hsec y => OMA.P_mo_206362.freeForget_surj p ι hsec y,
      fun I J L p q => OMA.P_mo_206362.freeForget_comp p q⟩
  · exact fun I m _ p ι hsec => OMA.P_mo_206362.inverseGalois m p ι hsec
  · refine ⟨fun I _ x y hxy => OMA.P_mo_206362.nonabelian_of_ne x y hxy,
      ⟨OMA.P_mo_206362.freeGrp_unit_abelian, OMA.P_mo_206362.profinite_unit_abelian⟩,
      OMA.P_mo_206362.freeGrp_rank_invariant⟩
