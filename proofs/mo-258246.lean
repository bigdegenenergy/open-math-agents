import OMAStatements.S_mo_258246
import Mathlib

open OMA.S_mo_258246

namespace OMA.P_mo_258246

/-! ## General formulas -/

lemma japp (a b v : ℕ → ℚ) (j : ℕ) :
    jacobiApply a b v j =
      (if j = 0 then 0 else a (j - 1) * v (j - 1)) + b j * v j + a j * v (j + 1) := by
  cases j with
  | zero => simp [jacobiApply]
  | succ n => simp [jacobiApply]

lemma fapp (v : ℕ → ℚ) (k : ℕ) :
    freeJacobiApply v k = (if k = 0 then 0 else v (k - 1)) + v (k + 1) := by
  unfold freeJacobiApply
  rw [japp]
  split_ifs <;> ring

lemma fapp0 (v : ℕ → ℚ) (h0 : v 0 = 0) (k : ℕ) :
    freeJacobiApply v k = v (k - 1) + v (k + 1) := by
  rw [fapp]
  split_ifs with h
  · subst h; simp [h0]
  · rfl

lemma green (a b u w : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (u j * jacobiApply a b w j - jacobiApply a b u j * w j) =
      a n * (u n * w (n + 1) - u (n + 1) * w n) := by
  induction n with
  | zero => simp [japp] <;> ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, japp a b w (n + 1), japp a b u (n + 1)]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    ring

lemma symm_sum (a b u w : ℕ → ℚ) (n : ℕ) (hu : u (n + 1) = 0) (hw : w (n + 1) = 0) :
    ∑ j ∈ Finset.range (n + 1), u j * jacobiApply a b w j =
      ∑ j ∈ Finset.range (n + 1), jacobiApply a b u j * w j := by
  have h := green a b u w n
  simp only [hu, hw, mul_zero, zero_mul, sub_zero, Finset.sum_sub_distrib] at h
  linarith

/-! ## Part 2: Christoffel–Darboux -/

lemma poly_eig (a b : ℕ → ℚ) (ha : ∀ n, a n ≠ 0) (x : ℚ) (k : ℕ) :
    jacobiApply a b (fun n => jacobiPolyEval a b n x) k = x * jacobiPolyEval a b k x := by
  cases k with
  | zero =>
    have h0 := ha 0
    simp only [jacobiApply, jacobiPolyEval]
    field_simp
    ring
  | succ n =>
    have h1 := ha (n + 1)
    have h2 : jacobiPolyEval a b (n + 2) x =
        ((x - b (n + 1)) * jacobiPolyEval a b (n + 1) x - a n * jacobiPolyEval a b n x) /
          a (n + 1) := rfl
    show a n * jacobiPolyEval a b n x + b (n + 1) * jacobiPolyEval a b (n + 1) x +
        a (n + 1) * jacobiPolyEval a b (n + 2) x = x * jacobiPolyEval a b (n + 1) x
    rw [h2]
    field_simp
    ring

theorem part2 : ∀ (a b : ℕ → ℚ), (∀ n, a n ≠ 0) →
      ∀ (n : ℕ) (x y : ℚ),
        (x - y) * (∑ k ∈ Finset.range (n + 1), jacobiPolyEval a b k x * jacobiPolyEval a b k y) =
          a n * (jacobiPolyEval a b (n + 1) x * jacobiPolyEval a b n y -
            jacobiPolyEval a b n x * jacobiPolyEval a b (n + 1) y) := by
  intro a b ha n x y
  have h := green a b (fun k => jacobiPolyEval a b k x) (fun k => jacobiPolyEval a b k y) n
  simp only [poly_eig a b ha] at h
  rw [Finset.mul_sum]
  have e : ∑ i ∈ Finset.range (n + 1), (x - y) * (jacobiPolyEval a b i x * jacobiPolyEval a b i y)
      = - ∑ j ∈ Finset.range (n + 1), (jacobiPolyEval a b j x * (y * jacobiPolyEval a b j y) -
          x * jacobiPolyEval a b j x * jacobiPolyEval a b j y) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e, h]
  ring

/-! ## Part 1: inverse spectral uniqueness -/

lemma iter_succ (a b : ℕ → ℚ) (k : ℕ) :
    jacobiIter a b (k + 1) (basisVec 0) = jacobiApply a b (jacobiIter a b k (basisVec 0)) := rfl

lemma supp (a b : ℕ → ℚ) : ∀ k j, k < j → jacobiIter a b k (basisVec 0) j = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j ≠ 0 := by omega
    simp [jacobiIter, basisVec, this]
  | succ k ih =>
    intro j hj
    rw [iter_succ, japp, ih j (by omega), ih (j + 1) (by omega)]
    have : j ≠ 0 := by omega
    rw [if_neg this, ih (j - 1) (by omega)]
    ring

lemma top (a b : ℕ → ℚ) : ∀ k, jacobiIter a b k (basisVec 0) k = ∏ i ∈ Finset.range k, a i := by
  intro k
  induction k with
  | zero => simp [jacobiIter, basisVec]
  | succ k ih =>
    rw [iter_succ, japp, supp a b k (k + 1) (by omega), supp a b k (k + 1 + 1) (by omega),
      Finset.prod_range_succ, if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel, ih]
    ring

lemma moment_eq (a b : ℕ → ℚ) : ∀ i k n, i + k ≤ n →
    spectralMoment a b (i + k) = ∑ j ∈ Finset.range (n + 1),
      jacobiIter a b i (basisVec 0) j * jacobiIter a b k (basisVec 0) j := by
  intro i
  induction i with
  | zero =>
    intro k n _
    simp [spectralMoment, jacobiIter, basisVec]
  | succ i ih =>
    intro k n h
    rw [show i + 1 + k = i + (k + 1) by ring, ih (k + 1) n (by omega), iter_succ, iter_succ]
    exact symm_sum a b _ _ n (supp a b i (n + 1) (by omega)) (supp a b k (n + 1) (by omega))

lemma apply_congr_supp (a b a' b' u : ℕ → ℚ) (k : ℕ) (hu : ∀ j, k < j → u j = 0)
    (ha : ∀ i, i ≤ k → a i = a' i) (hb : ∀ i, i ≤ k → b i = b' i) :
    jacobiApply a b u = jacobiApply a' b' u := by
  funext j
  rw [japp, japp]
  by_cases hj : j ≤ k
  · rw [ha j hj, hb j hj]
    split_ifs with h0
    · rfl
    · rw [ha (j - 1) (by omega)]
  · rw [hu j (by omega), hu (j + 1) (by omega)]
    split_ifs with h0
    · ring
    · by_cases hj' : j - 1 ≤ k
      · rw [ha (j - 1) hj']; ring
      · rw [hu (j - 1) (by omega)]; ring

lemma iter_congr (a b a' b' : ℕ → ℚ) (n : ℕ) (ha : ∀ i, i < n → a i = a' i)
    (hb : ∀ i, i < n → b i = b' i) :
    ∀ k, k ≤ n → jacobiIter a b k (basisVec 0) = jacobiIter a' b' k (basisVec 0) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [iter_succ, iter_succ, ← ih (by omega)]
    exact apply_congr_supp a b a' b' _ k (supp a b k) (fun i hi => ha i (by omega))
      (fun i hi => hb i (by omega))

theorem part1 : ∀ (a b a' b' : ℕ → ℚ),
      (∀ n, 0 < a n) → (∀ n, 0 < a' n) →
      (∀ k, spectralMoment a b k = spectralMoment a' b' k) →
      ∀ n, a n = a' n ∧ b n = b' n := by
  intro a b a' b' ha ha' hm n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hA : ∀ i, i < n → a i = a' i := fun i hi => (ih i hi).1
  have hB : ∀ i, i < n → b i = b' i := fun i hi => (ih i hi).2
  have hu' := iter_congr a b a' b' n hA hB n le_rfl
  have hun := top a b n
  have husupp := supp a b n
  have hodd := hm (n + (n + 1))
  rw [moment_eq a b n (n + 1) (n + (n + 1)) le_rfl, moment_eq a' b' n (n + 1) (n + (n + 1)) le_rfl,
    iter_succ a b n, iter_succ a' b' n, ← hu'] at hodd
  have hev := hm ((n + 1) + (n + 1))
  rw [moment_eq a b (n + 1) (n + 1) _ le_rfl, moment_eq a' b' (n + 1) (n + 1) _ le_rfl,
    iter_succ a b n, iter_succ a' b' n, ← hu'] at hev
  generalize jacobiIter a b n (basisVec 0) = u at hodd hev hun husupp
  have hpos : 0 < u n := by rw [hun]; exact Finset.prod_pos (fun i _ => ha i)
  -- odd moment gives b n
  have key1 : ∀ j, u j * jacobiApply a b u j - u j * jacobiApply a' b' u j =
      if j = n then u n * u n * (b n - b' n) else 0 := by
    intro j
    rw [japp, japp]
    rcases lt_trichotomy j n with h | h | h
    · rw [if_neg (show ¬ (j = n) by omega), hA j h, hB j h]
      split_ifs with h0
      · ring
      · rw [hA (j - 1) (by omega)]; ring
    · rw [h, if_pos rfl, husupp (n + 1) (by omega)]
      split_ifs with h0
      · ring
      · rw [hA (n - 1) (by omega)]; ring
    · rw [if_neg (show ¬ (j = n) by omega), husupp j h]; ring
  have hbn : b n = b' n := by
    have e : ∑ j ∈ Finset.range (n + (n + 1) + 1),
        (u j * jacobiApply a b u j - u j * jacobiApply a' b' u j) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [Finset.sum_congr rfl (fun j _ => key1 j), Finset.sum_ite_eq'] at e
    rw [if_pos (Finset.mem_range.2 (by omega))] at e
    have hne : u n * u n ≠ 0 := (mul_pos hpos hpos).ne'
    have := (mul_eq_zero.mp e).resolve_left hne
    linarith
  -- even moment gives a n
  have key2 : ∀ j, jacobiApply a b u j * jacobiApply a b u j -
      jacobiApply a' b' u j * jacobiApply a' b' u j =
      if j = n + 1 then u n * u n * (a n * a n - a' n * a' n) else 0 := by
    intro j
    rw [japp, japp]
    by_cases hj : j = n + 1
    · rw [if_pos hj, hj, husupp (n + 1) (by omega), husupp (n + 1 + 1) (by omega)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
    · rw [if_neg hj]
      rcases lt_or_gt_of_ne hj with h | h
      · have e1 : b j = b' j := by
          rcases Nat.lt_or_ge j n with h' | h'
          · exact hB j h'
          · rw [show j = n by omega]; exact hbn
        have e2 : a j * u (j + 1) = a' j * u (j + 1) := by
          rcases Nat.lt_or_ge j n with h' | h'
          · rw [hA j h']
          · rw [husupp (j + 1) (by omega)]; ring
        rw [e1, e2]
        split_ifs with h0
        · ring
        · rw [hA (j - 1) (by omega)]; ring
      · rw [husupp j (by omega), husupp (j + 1) (by omega)]
        split_ifs with h0
        · ring
        · rw [husupp (j - 1) (by omega)]; ring
  have han : a n = a' n := by
    have e : ∑ j ∈ Finset.range ((n + 1) + (n + 1) + 1),
        (jacobiApply a b u j * jacobiApply a b u j -
          jacobiApply a' b' u j * jacobiApply a' b' u j) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [Finset.sum_congr rfl (fun j _ => key2 j), Finset.sum_ite_eq'] at e
    rw [if_pos (Finset.mem_range.2 (by omega))] at e
    have hne : u n * u n ≠ 0 := (mul_pos hpos hpos).ne'
    have h5 := (mul_eq_zero.mp e).resolve_left hne
    have h6 : (a n - a' n) * (a n + a' n) = 0 := by linear_combination h5
    have h7 : a n + a' n ≠ 0 := by linarith [ha n, ha' n]
    have := (mul_eq_zero.mp h6).resolve_right h7
    linarith
  exact ⟨han, hbn⟩

/-! ## Sum shifting -/

lemma shiftL (g : ℕ → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (if k = 0 then 0 else g (k - 1)) = ∑ k ∈ Finset.range N, g k := by
  rw [Finset.sum_range_succ']
  simp

lemma shiftR (g : ℕ → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, g (k + 1) = ∑ k ∈ Finset.range (N + 1), g k - g 0 := by
  rw [Finset.sum_range_succ' g N]
  ring

lemma ite_sq (c : Prop) [Decidable c] (x : ℚ) :
    (if c then 0 else x) ^ 2 = if c then 0 else x ^ 2 := by
  split_ifs <;> simp

lemma pw3 (x y z : ℚ) : |x * (y + z)| ≤ x ^ 2 + y ^ 2 / 2 + z ^ 2 / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg (x - z),
    sq_nonneg (x + z)]

/-! ## Part 3 -/

theorem part3b : ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
    |l2Inner N v (freeJacobiApply v)| ≤ 2 * l2NormSq N v := by
  intro N v hv
  unfold l2Inner l2NormSq
  have h1 : ∀ k ∈ Finset.range N, |v k * freeJacobiApply v k| ≤
      v k ^ 2 + (if k = 0 then 0 else v (k - 1) ^ 2) / 2 + v (k + 1) ^ 2 / 2 := by
    intro k _
    rw [fapp]
    have := pw3 (v k) (if k = 0 then 0 else v (k - 1)) (v (k + 1))
    rw [ite_sq] at this
    exact this
  have s1 : ∑ k ∈ Finset.range N, (if k = 0 then 0 else v (k - 1) ^ 2) ≤
      ∑ k ∈ Finset.range N, v k ^ 2 := by
    have := shiftL (fun k => v k ^ 2) N
    rw [Finset.sum_range_succ] at this
    have h0 : 0 ≤ (if N = 0 then (0:ℚ) else v (N - 1) ^ 2) := by
      split_ifs <;> positivity
    linarith
  have s2 : ∑ k ∈ Finset.range N, v (k + 1) ^ 2 ≤ ∑ k ∈ Finset.range N, v k ^ 2 := by
    have := shiftR (fun k => v k ^ 2) N
    rw [Finset.sum_range_succ, hv N le_rfl] at this
    nlinarith [sq_nonneg (v 0)]
  calc |∑ k ∈ Finset.range N, v k * freeJacobiApply v k|
      ≤ ∑ k ∈ Finset.range N, |v k * freeJacobiApply v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N,
        (v k ^ 2 + (if k = 0 then 0 else v (k - 1) ^ 2) / 2 + v (k + 1) ^ 2 / 2) :=
        Finset.sum_le_sum h1
    _ = ∑ k ∈ Finset.range N, v k ^ 2 +
        (∑ k ∈ Finset.range N, (if k = 0 then 0 else v (k - 1) ^ 2)) / 2 +
        (∑ k ∈ Finset.range N, v (k + 1) ^ 2) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ 2 * ∑ k ∈ Finset.range N, v k ^ 2 := by linarith

lemma expand (N : ℕ) (x y : ℕ → ℚ) (μ : ℚ) :
    ∑ k ∈ Finset.range N, (x k - μ * y k) ^ 2 =
      ∑ k ∈ Finset.range N, x k ^ 2 - 2 * μ * ∑ k ∈ Finset.range N, y k * x k +
        μ ^ 2 * ∑ k ∈ Finset.range N, y k ^ 2 := by
  have h : ∀ k, (x k - μ * y k) ^ 2 = x k ^ 2 - 2 * μ * (y k * x k) + μ ^ 2 * y k ^ 2 := by
    intro k; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem part3a : ∀ (lam : ℚ), 2 < |lam| → ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
    (|lam| - 2) ^ 2 * l2NormSq N v ≤
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) := by
  intro lam hl N v hv
  have hb := part3b N v hv
  simp only [l2NormSq, l2Inner] at hb ⊢
  have hQ : ∑ k ∈ Finset.range (N + 1), v k ^ 2 = ∑ k ∈ Finset.range N, v k ^ 2 := by
    rw [Finset.sum_range_succ, hv N le_rfl]; ring
  have hI : ∑ k ∈ Finset.range (N + 1), v k * freeJacobiApply v k =
      ∑ k ∈ Finset.range N, v k * freeJacobiApply v k := by
    rw [Finset.sum_range_succ, hv N le_rfl]; ring
  have p2 : 0 ≤ ∑ k ∈ Finset.range (N + 1), (freeJacobiApply v k - 2 * v k) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have p3 : 0 ≤ ∑ k ∈ Finset.range (N + 1), (freeJacobiApply v k - (-2) * v k) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [expand] at p2 p3 ⊢
  rw [hQ, hI] at p2 p3 ⊢
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rcases le_or_gt 0 lam with h | h
  · rw [abs_of_nonneg h] at hl ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hl.le) (sub_nonneg.2 hb2)]
  · rw [abs_of_neg h] at hl ⊢
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ -lam - 2) (by linarith : (0:ℚ) ≤
      ∑ k ∈ Finset.range N, v k * freeJacobiApply v k + 2 * ∑ k ∈ Finset.range N, v k ^ 2)]

/-! ## Weyl sequences -/

def P (lam : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => lam * P lam (n + 1) - P lam n

lemma P_ss (lam : ℚ) (n : ℕ) : P lam (n + 2) = lam * P lam (n + 1) - P lam n := rfl

lemma P_inv (lam : ℚ) : ∀ n, P lam (n + 1) ^ 2 - lam * P lam (n + 1) * P lam n + P lam n ^ 2 = 1 := by
  intro n
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, P_ss]
    linear_combination ih

lemma P_low (lam : ℚ) (hl : |lam| ≤ 2) (n : ℕ) : 1 / 2 ≤ P lam (n + 1) ^ 2 + P lam n ^ 2 := by
  have h := P_inv lam n
  obtain ⟨h1, h2⟩ := abs_le.mp hl
  nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 2 + lam) (sq_nonneg (P lam (n + 1) + P lam n)),
    mul_nonneg (by linarith : (0:ℚ) ≤ 2 - lam) (sq_nonneg (P lam (n + 1) - P lam n))]

lemma P_sum (lam : ℚ) (hl : |lam| ≤ 2) : ∀ L : ℕ,
    (L : ℚ) / 4 + P lam L ^ 2 / 2 ≤ ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 := by
  intro L
  induction L with
  | zero => simp [P]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have := P_low lam hl L
    push_cast
    linarith

lemma P_up (lam : ℚ) (hl : |lam| < 2) (n : ℕ) :
    (1 - |lam| / 2) * (P lam (n + 1) ^ 2 + P lam n ^ 2) ≤ 1 := by
  have h := P_inv lam n
  have h1 : lam ≤ |lam| := le_abs_self lam
  have h2 : -lam ≤ |lam| := neg_le_abs lam
  nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ |lam| + lam) (sq_nonneg (P lam (n + 1) - P lam n)),
    mul_nonneg (by linarith : (0:ℚ) ≤ |lam| - lam) (sq_nonneg (P lam (n + 1) + P lam n))]

lemma P_two (lam s : ℚ) (hs : lam = 2 * s) (hs2 : s ^ 2 = 1) :
    ∀ n, P lam n = n * s ^ (n + 1) ∧ P lam (n + 1) = (n + 1) * s ^ (n + 2) := by
  intro n
  induction n with
  | zero => simp [P]; nlinarith [hs2]
  | succ n ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, P_ss, ih.1, ih.2]
    push_cast
    linear_combination ((n:ℚ) * s ^ (n + 1)) * hs2 + (((n:ℚ) + 1) * s ^ (n + 2)) * hs

lemma P_two_sq (lam : ℚ) (hl : |lam| = 2) (n : ℕ) : P lam n ^ 2 = (n : ℚ) ^ 2 := by
  have hs2 : (lam / 2) ^ 2 = 1 := by
    have : lam ^ 2 = 4 := by rw [← sq_abs, hl]; norm_num
    rw [div_pow, this]; norm_num
  rw [(P_two lam (lam / 2) (by ring) hs2 n).1, mul_pow, ← pow_mul,
    show (n + 1) * 2 = 2 * (n + 1) by ring, pow_mul, hs2, one_pow, mul_one]

lemma sum_sq_nat (L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), ((j : ℚ)) ^ 2 = (L : ℚ) * (L + 1) * (2 * L + 1) / 6 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma weyl_exists (lam : ℚ) (hl : |lam| ≤ 2) (ε : ℚ) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧
      1 + P lam (L + 1) ^ 2 + P lam L ^ 2 < ε * ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 := by
  rcases lt_or_eq_of_le hl with hlt | heq
  · set c := 1 - |lam| / 2 with hc_def
    have hc : 0 < c := by rw [hc_def]; linarith
    obtain ⟨L, hL⟩ := exists_nat_gt (4 * (1 + 1 / c) / ε + 1)
    have hB : 0 < 4 * (1 + 1 / c) / ε := by positivity
    refine ⟨L, ?_, ?_⟩
    · have : (1:ℚ) < L := by linarith
      exact_mod_cast this.le
    · have h1 : P lam (L + 1) ^ 2 + P lam L ^ 2 ≤ 1 / c := by
        rw [le_div_iff₀ hc]; nlinarith [P_up lam hlt L]
      have h2 : 4 * (1 + 1 / c) < L * ε := by
        have := (div_lt_iff₀ hε).mp (by linarith : 4 * (1 + 1 / c) / ε < L)
        linarith
      have h3 := P_sum lam hl L
      have h4 : (L : ℚ) / 4 ≤ ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 := by
        nlinarith [sq_nonneg (P lam L)]
      have h5 := mul_le_mul_of_nonneg_left h4 hε.le
      nlinarith
  · obtain ⟨L, hL⟩ := exists_nat_gt (18 / ε + 1)
    have hL0 : (0:ℚ) ≤ L := by positivity
    have hL1 : (1:ℚ) < L := by have : 0 < 18 / ε := by positivity
                               linarith
    refine ⟨L, by exact_mod_cast hL1.le, ?_⟩
    have e1 : ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 =
        ∑ j ∈ Finset.range (L + 1), ((j : ℚ)) ^ 2 :=
      Finset.sum_congr rfl (fun j _ => P_two_sq lam heq j)
    rw [e1, sum_sq_nat, P_two_sq lam heq, P_two_sq lam heq]
    push_cast
    have hεL : 18 < ε * L := by
      have := (div_lt_iff₀ hε).mp (by linarith : 18 / ε < L)
      linarith
    have a1 : (18:ℚ) * (L + 1) ^ 2 < ε * L * (L + 1) ^ 2 := by
      have : (0:ℚ) < (L + 1) ^ 2 := by positivity
      nlinarith
    have a2 : ε * L * (L + 1) ^ 2 ≤ ε * L * ((L + 1) * (2 * L + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have a3 : 1 + ((L:ℚ) + 1) ^ 2 + (L:ℚ) ^ 2 ≤ 3 * (L + 1) ^ 2 := by nlinarith
    nlinarith

/-- The shifted Weyl vector. -/
def wv (lam : ℚ) (s L : ℕ) (k : ℕ) : ℚ := if k < s + L then P lam (k + 1 - s) else 0

lemma weyl_err (lam : ℚ) (s L : ℕ) (hs : 1 ≤ s) (hL : 1 ≤ L) (k : ℕ) :
    freeJacobiApply (wv lam s L) k - lam * wv lam s L k =
      if k + 1 = s then 1 else if k + 1 = s + L then -P lam (L + 1)
      else if k = s + L then P lam L else 0 := by
  have gin : ∀ i m, i < s + L → i + 1 - s = m → wv lam s L i = P lam m := by
    intro i m h1 h2; simp only [wv, if_pos h1, h2]
  have gout : ∀ i, s + L ≤ i → wv lam s L i = 0 := by
    intro i h; simp only [wv, if_neg (show ¬ (i < s + L) by omega)]
  rw [fapp0 _ (gin 0 0 (by omega) (by omega))]
  rcases Nat.lt_or_ge (k + 1) s with hA | hA
  · rw [gin (k - 1) 0 (by omega) (by omega), gin k 0 (by omega) (by omega),
      gin (k + 1) 0 (by omega) (by omega), if_neg (show ¬ (k + 1 = s) by omega),
      if_neg (show ¬ (k + 1 = s + L) by omega), if_neg (show ¬ (k = s + L) by omega)]
    simp [P]
  rcases Nat.eq_or_lt_of_le hA with hB | hB
  · rw [gin (k - 1) 0 (by omega) (by omega), gin k 0 (by omega) (by omega),
      gin (k + 1) 1 (by omega) (by omega), if_pos hB.symm]
    simp [P]
  rcases Nat.lt_or_ge (k + 1) (s + L) with hC | hC
  · rw [gin (k - 1) (k - s) (by omega) (by omega), gin k (k - s + 1) (by omega) (by omega),
      gin (k + 1) (k - s + 2) (by omega) (by omega), if_neg (show ¬ (k + 1 = s) by omega),
      if_neg (show ¬ (k + 1 = s + L) by omega), if_neg (show ¬ (k = s + L) by omega), P_ss]
    ring
  rcases Nat.eq_or_lt_of_le hC with hD | hD
  · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [gin (k - 1) L' (by omega) (by omega), gin k (L' + 1) (by omega) (by omega),
      gout (k + 1) (by omega), if_neg (show ¬ (k + 1 = s) by omega), if_pos hD.symm,
      show L' + 1 + 1 = L' + 2 by ring, P_ss]
    ring
  rcases Nat.eq_or_lt_of_le hD with hE | hE
  · rw [gin (k - 1) L (by omega) (by omega), gout k (by omega), gout (k + 1) (by omega),
      if_neg (show ¬ (k + 1 = s) by omega), if_neg (show ¬ (k + 1 = s + L) by omega),
      if_pos (show k = s + L by omega)]
    ring
  · rw [gout (k - 1) (by omega), gout k (by omega), gout (k + 1) (by omega),
      if_neg (show ¬ (k + 1 = s) by omega), if_neg (show ¬ (k + 1 = s + L) by omega),
      if_neg (show ¬ (k = s + L) by omega)]
    ring

lemma weyl_err_sum (lam : ℚ) (s L : ℕ) (hs : 1 ≤ s) (hL : 1 ≤ L) :
    l2NormSq (s + L + 1) (fun k => freeJacobiApply (wv lam s L) k - lam * wv lam s L k) =
      1 + P lam (L + 1) ^ 2 + P lam L ^ 2 := by
  unfold l2NormSq
  have h : ∀ k, (freeJacobiApply (wv lam s L) k - lam * wv lam s L k) ^ 2 =
      (if k = s - 1 then 1 else 0) + (if k = s + L - 1 then P lam (L + 1) ^ 2 else 0) +
        (if k = s + L then P lam L ^ 2 else 0) := by
    intro k
    rw [weyl_err lam s L hs hL k]
    by_cases h1 : k + 1 = s
    · rw [if_pos h1, if_pos (show k = s - 1 by omega), if_neg (show ¬ (k = s + L - 1) by omega),
        if_neg (show ¬ (k = s + L) by omega)]
      ring
    rw [if_neg h1, if_neg (show ¬ (k = s - 1) by omega)]
    by_cases h2 : k + 1 = s + L
    · rw [if_pos h2, if_pos (show k = s + L - 1 by omega), if_neg (show ¬ (k = s + L) by omega)]
      ring
    rw [if_neg h2, if_neg (show ¬ (k = s + L - 1) by omega)]
    by_cases h3 : k = s + L
    · rw [if_pos h3, if_pos h3]; ring
    · rw [if_neg h3, if_neg h3]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]

lemma weyl_norm (lam : ℚ) (s L : ℕ) (hs : 1 ≤ s) :
    l2NormSq (s + L) (wv lam s L) = ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 := by
  unfold l2NormSq
  rw [Finset.sum_range_add, Finset.sum_range_succ']
  have h1 : ∑ k ∈ Finset.range s, wv lam s L k ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [wv, if_pos (show k < s + L by omega), show k + 1 - s = 0 by omega, P]
    ring
  have h2 : ∀ x ∈ Finset.range L, wv lam s L (s + x) ^ 2 = P lam (x + 1) ^ 2 := by
    intro x hx
    rw [Finset.mem_range] at hx
    simp only [wv, if_pos (show s + x < s + L by omega), show s + x + 1 - s = x + 1 by omega]
  rw [h1, Finset.sum_congr rfl h2]
  simp [P]

lemma weyl_supp (lam : ℚ) (s L : ℕ) : HasSupport (s + L) (wv lam s L) := by
  intro k hk
  simp only [wv, if_neg (show ¬ (k < s + L) by omega)]

lemma weyl_low (lam : ℚ) (s L : ℕ) (k : ℕ) (hk : k < s) : wv lam s L k = 0 := by
  by_cases h : k < s + L
  · simp only [wv, if_pos h, show k + 1 - s = 0 by omega, P]
  · simp only [wv, if_neg h]

theorem part3c : ∀ (lam : ℚ), |lam| ≤ 2 → ∀ (ε : ℚ), 0 < ε →
    ∃ (N : ℕ) (v : ℕ → ℚ), HasSupport N v ∧ 0 < l2NormSq N v ∧
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) < ε * l2NormSq N v := by
  intro lam hl ε hε
  obtain ⟨L, hL1, hL⟩ := weyl_exists lam hl ε hε
  refine ⟨1 + L, wv lam 1 L, weyl_supp lam 1 L, ?_, ?_⟩
  · rw [weyl_norm lam 1 L le_rfl]
    have := P_sum lam hl L
    have : (1:ℚ) ≤ L := by exact_mod_cast hL1
    nlinarith [sq_nonneg (P lam L)]
  · rw [weyl_err_sum lam 1 L le_rfl hL1, weyl_norm lam 1 L le_rfl]
    exact hL

/-! ## Perturbation bounds -/

lemma mulsq (c x δ : ℚ) (h : |c| ≤ δ ∨ x = 0) : (c * x) ^ 2 ≤ δ ^ 2 * x ^ 2 := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := abs_le.mp h
    have : c ^ 2 ≤ δ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℚ) ≤ δ + c)]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg x)]
  · subst h; simp

lemma KB (α β : ℕ → ℚ) (δ : ℚ) (N : ℕ) (v : ℕ → ℚ) (hv : HasSupport N v)
    (hα : ∀ j, |α j| ≤ δ ∨ (v j = 0 ∧ v (j + 1) = 0)) (hβ : ∀ j, |β j| ≤ δ ∨ v j = 0) :
    ∑ k ∈ Finset.range (N + 1), (jacobiApply α β v k) ^ 2 ≤
      9 * δ ^ 2 * ∑ k ∈ Finset.range N, v k ^ 2 := by
  have pw : ∀ k, (jacobiApply α β v k) ^ 2 ≤ 3 * δ ^ 2 *
      ((if k = 0 then 0 else v (k - 1) ^ 2) + v k ^ 2 + v (k + 1) ^ 2) := by
    intro k
    rw [japp]
    have hY := mulsq (β k) (v k) δ (hβ k)
    have hZ := mulsq (α k) (v (k + 1)) δ (by rcases hα k with h | h; exact Or.inl h; exact Or.inr h.2)
    have hX : (if k = 0 then 0 else α (k - 1) * v (k - 1)) ^ 2 ≤
        δ ^ 2 * (if k = 0 then 0 else v (k - 1) ^ 2) := by
      split_ifs with h0
      · simp
      · apply mulsq
        rcases hα (k - 1) with h | h
        · exact Or.inl h
        · exact Or.inr h.1
    set X := (if k = 0 then 0 else α (k - 1) * v (k - 1))
    set X2 := (if k = 0 then 0 else v (k - 1) ^ 2)
    nlinarith [sq_nonneg (X - β k * v k), sq_nonneg (X - α k * v (k + 1)),
      sq_nonneg (β k * v k - α k * v (k + 1))]
  have s1 := shiftL (fun k => v k ^ 2) N
  have s2 : ∑ k ∈ Finset.range (N + 1), v k ^ 2 = ∑ k ∈ Finset.range N, v k ^ 2 := by
    rw [Finset.sum_range_succ, hv N le_rfl]; ring
  have s3 : ∑ k ∈ Finset.range (N + 1), v (k + 1) ^ 2 ≤ ∑ k ∈ Finset.range N, v k ^ 2 := by
    have := shiftR (fun k => v k ^ 2) (N + 1)
    have e : ∑ k ∈ Finset.range (N + 1 + 1), v k ^ 2 = ∑ k ∈ Finset.range N, v k ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hv N le_rfl, hv (N + 1) (by omega)]; ring
    rw [e] at this
    nlinarith [sq_nonneg (v 0)]
  calc ∑ k ∈ Finset.range (N + 1), (jacobiApply α β v k) ^ 2
      ≤ ∑ k ∈ Finset.range (N + 1), 3 * δ ^ 2 *
        ((if k = 0 then 0 else v (k - 1) ^ 2) + v k ^ 2 + v (k + 1) ^ 2) :=
        Finset.sum_le_sum (fun k _ => pw k)
    _ = 3 * δ ^ 2 * (∑ k ∈ Finset.range (N + 1), (if k = 0 then 0 else v (k - 1) ^ 2) +
        ∑ k ∈ Finset.range (N + 1), v k ^ 2 + ∑ k ∈ Finset.range (N + 1), v (k + 1) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 9 * δ ^ 2 * ∑ k ∈ Finset.range N, v k ^ 2 := by
        rw [s1, s2]
        have : 0 ≤ δ ^ 2 := sq_nonneg δ
        nlinarith

lemma pert_diff (a b : ℕ → ℚ) (M : ℕ) (v : ℕ → ℚ) (k : ℕ) :
    jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k =
      jacobiApply (fun j => a j - (if j < M then a j else 1))
        (fun j => b j - (if j < M then b j else 0)) v k := by
  unfold jacobiPerturbTrunc jacobiPerturb freeJacobiApply
  simp only [japp]
  split_ifs <;> ring

theorem part4b : ∀ (a b : ℕ → ℚ), IsHilbertSchmidt a b → InSzegoClass a b := by
  intro a b h
  obtain ⟨C, hC⟩ := h
  intro ε hε
  by_contra hne
  push_neg at hne
  have hsq : ∀ x : ℚ, ε ≤ |x| → ε ^ 2 ≤ x ^ 2 := by
    intro x hx
    have := mul_le_mul hx hx hε.le (abs_nonneg x)
    rw [abs_mul_abs_self] at this
    nlinarith
  let T : ℕ → ℚ := fun N => ∑ k ∈ Finset.range N, (b k ^ 2 + (a k - 1) ^ 2)
  have hT : ∀ N, T N ≤ C := by
    intro N
    simp only [T, Finset.sum_add_distrib]
    exact hC N
  have hmono : ∀ N n, N ≤ n → T N ≤ T n := by
    intro N n hn
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
    intro i _ _
    positivity
  have claim : ∀ m : ℕ, ∃ N, (m : ℚ) * ε ^ 2 ≤ T N := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp [T]⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, hbad⟩ := hne N
      refine ⟨n + 1, ?_⟩
      have e : T (n + 1) = T n + (b n ^ 2 + (a n - 1) ^ 2) := Finset.sum_range_succ _ _
      have hterm : ε ^ 2 ≤ b n ^ 2 + (a n - 1) ^ 2 := by
        by_cases hb : |b n| < ε
        · have := hsq _ (hbad hb)
          nlinarith [sq_nonneg (b n)]
        · have := hsq _ (not_lt.mp hb)
          nlinarith [sq_nonneg (a n - 1)]
      have := hmono N n hn
      rw [e]
      push_cast
      linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ε ^ 2)
  obtain ⟨N, hN⟩ := claim m
  have := (div_lt_iff₀ hε2).mp hm
  linarith [hT N]

theorem part4a : ∀ (a b : ℕ → ℚ),
    InSzegoClass a b ↔
      ∀ (ε : ℚ), 0 < ε → ∃ M : ℕ, ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
        l2NormSq (N + 1) (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ≤
          ε * l2NormSq N v := by
  intro a b
  constructor
  · intro hS ε hε
    set δ := min 1 ε / 3 with hδ
    have hm0 : 0 < min 1 ε := lt_min one_pos hε
    have hδpos : 0 < δ := by rw [hδ]; positivity
    have h9 : 9 * δ ^ 2 ≤ ε := by
      have h1 : min 1 ε ≤ 1 := min_le_left _ _
      have h2 : min 1 ε ≤ ε := min_le_right _ _
      rw [hδ]
      nlinarith
    obtain ⟨M, hM⟩ := hS δ hδpos
    refine ⟨M, fun N v hv => ?_⟩
    unfold l2NormSq
    simp only [pert_diff]
    have hK := KB (fun j => a j - (if j < M then a j else 1))
      (fun j => b j - (if j < M then b j else 0)) δ N v hv
      (fun j => by
        left
        by_cases hj : j < M
        · simp only [if_pos hj, sub_self, abs_zero]; exact hδpos.le
        · simp only [if_neg hj]; exact (hM j (by omega)).2.le)
      (fun j => by
        left
        by_cases hj : j < M
        · simp only [if_pos hj, sub_self, abs_zero]; exact hδpos.le
        · simp only [if_neg hj, sub_zero]; exact (hM j (by omega)).1.le)
    have hQ : 0 ≤ ∑ k ∈ Finset.range N, v k ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc _ ≤ 9 * δ ^ 2 * ∑ k ∈ Finset.range N, v k ^ 2 := hK
      _ ≤ ε * ∑ k ∈ Finset.range N, v k ^ 2 := mul_le_mul_of_nonneg_right h9 hQ
  · intro H ε hε
    obtain ⟨M, hM⟩ := H (ε ^ 2 / 2) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    have hv : HasSupport (n + 1) (basisVec n) := by
      intro k hk
      simp only [basisVec, if_neg (show ¬ (k = n) by omega)]
    have h := hM (n + 1) (basisVec n) hv
    have hnorm : l2NormSq (n + 1) (basisVec n) = 1 := by
      unfold l2NormSq basisVec
      have : ∀ k, ((if k = n then (1:ℚ) else 0)) ^ 2 = if k = n then 1 else 0 := by
        intro k; split_ifs <;> norm_num
      simp only [this, Finset.sum_ite_eq', Finset.mem_range]
      rw [if_pos (by omega)]
    rw [hnorm, mul_one] at h
    unfold l2NormSq at h
    simp only [pert_diff] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have h0 : 0 ≤ ∑ k ∈ Finset.range n, (jacobiApply (fun j => a j - (if j < M then a j else 1))
        (fun j => b j - (if j < M then b j else 0)) (basisVec n) k) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have e1 : jacobiApply (fun j => a j - (if j < M then a j else 1))
        (fun j => b j - (if j < M then b j else 0)) (basisVec n) n = b n := by
      rw [japp]
      simp only [basisVec, if_neg (show ¬ (n < M) by omega), if_pos rfl,
        if_neg (show ¬ (n + 1 = n) by omega)]
      split_ifs <;> first | omega | ring
    have e2 : jacobiApply (fun j => a j - (if j < M then a j else 1))
        (fun j => b j - (if j < M then b j else 0)) (basisVec n) (n + 1) = a n - 1 := by
      rw [japp]
      simp only [basisVec, if_neg (show ¬ (n < M) by omega), if_neg (show ¬ (n + 1 = 0) by omega),
        Nat.add_sub_cancel, if_pos rfl, if_neg (show ¬ (n + 1 = n) by omega),
        if_neg (show ¬ (n + 1 + 1 = n) by omega)]
      simp <;> ring
    rw [e1, e2] at h
    have hb2 : b n ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a n - 1)]
    have ha2 : (a n - 1) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (b n)]
    exact ⟨abs_lt_of_sq_lt_sq hb2 hε.le, abs_lt_of_sq_lt_sq ha2 hε.le⟩

/-! ## Part 5 -/

lemma split_free (a b v : ℕ → ℚ) (k : ℕ) :
    jacobiApply a b v k = freeJacobiApply v k + jacobiApply (fun j => a j - 1) b v k := by
  unfold freeJacobiApply
  rw [japp, japp, japp]
  split_ifs <;> ring

theorem part5 : ∀ (a b : ℕ → ℚ), InSzegoClass a b →
      ∀ (lam : ℚ), |lam| ≤ 2 → ∀ (M₀ : ℕ) (ε : ℚ), 0 < ε →
        ∃ (N : ℕ) (v : ℕ → ℚ), M₀ < N ∧ HasSupport N v ∧ (∀ k, k < M₀ → v k = 0) ∧
          0 < l2NormSq N v ∧
          l2NormSq (N + 1) (fun k => jacobiApply a b v k - lam * v k) < ε * l2NormSq N v := by
  intro a b hS lam hl M₀ ε hε
  set δ := min 1 (ε / 72) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : 18 * δ ^ 2 ≤ ε / 4 := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ ε / 72 := min_le_right _ _
    nlinarith
  obtain ⟨T, hT⟩ := hS δ hδpos
  obtain ⟨L, hL1, hL⟩ := weyl_exists lam hl (ε / 4) (by positivity)
  set s := M₀ + T + 1 with hs
  have hs1 : 1 ≤ s := by omega
  refine ⟨s + L, wv lam s L, by omega, weyl_supp lam s L,
    fun k hk => weyl_low lam s L k (by omega), ?_, ?_⟩
  · rw [weyl_norm lam s L hs1]
    have := P_sum lam hl L
    have : (1:ℚ) ≤ L := by exact_mod_cast hL1
    nlinarith [sq_nonneg (P lam L)]
  · have hS0 := P_sum lam hl L
    have hL1' : (1:ℚ) ≤ L := by exact_mod_cast hL1
    have hSpos : 0 < ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 := by
      nlinarith [sq_nonneg (P lam L)]
    have herr := weyl_err_sum lam s L hs1 hL1
    have hK := KB (fun j => a j - 1) b δ (s + L) (wv lam s L) (weyl_supp lam s L)
      (fun j => by
        by_cases hj : T ≤ j
        · left; exact (hT j hj).2.le
        · right; exact ⟨weyl_low lam s L j (by omega), weyl_low lam s L (j + 1) (by omega)⟩)
      (fun j => by
        by_cases hj : T ≤ j
        · left; exact (hT j hj).1.le
        · right; exact weyl_low lam s L j (by omega))
    have hn := weyl_norm lam s L hs1
    unfold l2NormSq at hn herr ⊢
    rw [hn] at hK ⊢
    have hsplit : ∀ k, (jacobiApply a b (wv lam s L) k - lam * wv lam s L k) ^ 2 ≤
        2 * (freeJacobiApply (wv lam s L) k - lam * wv lam s L k) ^ 2 +
          2 * (jacobiApply (fun j => a j - 1) b (wv lam s L) k) ^ 2 := by
      intro k
      rw [split_free a b (wv lam s L) k]
      nlinarith [sq_nonneg (freeJacobiApply (wv lam s L) k - lam * wv lam s L k -
        jacobiApply (fun j => a j - 1) b (wv lam s L) k)]
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (s + L + 1)) => hsplit k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, herr] at hsum
    have hδS : 18 * δ ^ 2 * ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 ≤
        ε / 4 * ∑ j ∈ Finset.range (L + 1), P lam j ^ 2 :=
      mul_le_mul_of_nonneg_right hδ2 hSpos.le
    nlinarith

end OMA.P_mo_258246

theorem OMA.solution : type_of% @OMA.S_mo_258246.main := by
  exact ⟨OMA.P_mo_258246.part1, OMA.P_mo_258246.part2,
    ⟨OMA.P_mo_258246.part3a, OMA.P_mo_258246.part3b, OMA.P_mo_258246.part3c⟩,
    ⟨OMA.P_mo_258246.part4a, OMA.P_mo_258246.part4b⟩, OMA.P_mo_258246.part5⟩
