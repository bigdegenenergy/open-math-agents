import OMAStatements.S_mo_143516

open OMA.S_mo_143516

namespace OMA.P_mo_143516

def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

def between {U V : Type} [Fintype U] [Fintype V] (s : U → Bool) (t : V → Bool) : ℕ :=
  ∑ u, ∑ v, bit (s u ≠ t v)

lemma between_eq {U V : Type} [Fintype U] [Fintype V] (s : U → Bool) (t : V → Bool) :
    between s t = sideSize s false * sideSize t true + sideSize s true * sideSize t false := by
  have h (a b : Bool) :
      bit (a ≠ b) = bit (a = false) * bit (b = true) + bit (a = true) * bit (b = false) := by
    cases a <;> cases b <;> decide
  simp_rw [between, h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sideSize, bit]

lemma between_comm {U V : Type} [Fintype U] [Fintype V] (s : U → Bool) (t : V → Bool) :
    between s t = between t s := by
  rw [between_eq, between_eq]
  ring

lemma side_total {V : Type} [Fintype V] (s : V → Bool) :
    sideSize s false + sideSize s true = Fintype.card V := by
  unfold sideSize
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u _
      cases s u <;> simp
    _ = _ := by simp

def coreAdj {n : ℕ} (u v : Vertex n) : Bool :=
  decide (u.1 = v.1 ∧ u.2.1 ≠ v.2.1)

def copyAdj {n : ℕ} (A : Fin n → Fin n → Bool) (u v : Vertex n) : Bool :=
  if u.2.1 = v.2.1 ∧ u.2.2 = marker n ∧ v.2.2 = marker n then A u.1 v.1 else false

def denseAdj {n : ℕ} (A : Fin n → Fin n → Bool) (u v : Vertex n) : Bool :=
  coreAdj u v || copyAdj A u v

lemma reduce_valid {n : ℕ} {A : Fin n → Fin n → Bool} (hA : Valid A) :
    Valid (reduceGraph A) := by
  refine ⟨?_, fun u => by simp [reduceGraph, projection]⟩
  intro u v
  by_cases h : u = v
  · subst v
    rfl
  by_cases hb : u.2.1 = v.2.1
  · have hb₁ : ¬ u.2.1 ≠ v.2.1 := fun hn => hn hb
    have hb₂ : ¬ v.2.1 ≠ u.2.1 := fun hn => hn hb.symm
    by_cases hm : u.2.2 = marker n ∧ v.2.2 = marker n
    · simp only [reduceGraph, projection, if_neg h, if_neg (Ne.symm h),
        if_neg hb₁, if_neg hb₂, if_pos hm, if_pos hm.symm]
      rw [hA.1 u.1 v.1]
    · have hm' : ¬ (v.2.2 = marker n ∧ u.2.2 = marker n) := fun hh => hm hh.symm
      simp only [reduceGraph, projection, if_neg h, if_neg (Ne.symm h),
        if_neg hb₁, if_neg hb₂, if_neg hm, if_neg hm']
  · by_cases hi : u.1 = v.1 <;>
      simp [reduceGraph, projection, h, Ne.symm h, hb, Ne.symm hb, hi, eq_comm]

lemma complement_bit {n : ℕ} (A : Fin n → Fin n → Bool) (u v : Vertex n) (s : Vertex n → Bool) :
    bit (reduceGraph A u v = true ∧ s u ≠ s v) +
      bit (denseAdj A u v = true ∧ s u ≠ s v) = bit (s u ≠ s v) := by
  by_cases h : u = v
  · subst v
    simp [bit]
  by_cases hb : u.2.1 = v.2.1
  · by_cases hm : u.2.2 = marker n ∧ v.2.2 = marker n
    · cases he : A u.1 v.1 <;>
        simp [bit, reduceGraph, projection, denseAdj, coreAdj, copyAdj, h, hb, hm, he]
    · simp [bit, reduceGraph, projection, denseAdj, coreAdj, copyAdj, h, hb, hm]
  · by_cases hi : u.1 = v.1 <;>
      simp [bit, reduceGraph, projection, denseAdj, coreAdj, copyAdj, h, hb, hi]

/-- For a fixed bipartition, the graph and its complement partition the crossing pairs. -/
lemma complement_cut {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) :
    doubleCut (reduceGraph A) s + doubleCut (denseAdj A) s =
      2 * sideSize s false * sideSize s true := by
  change (∑ u, ∑ v, bit (reduceGraph A u v = true ∧ s u ≠ s v)) +
      (∑ u, ∑ v, bit (denseAdj A u v = true ∧ s u ≠ s v)) = _
  simp only [← Finset.sum_add_distrib, complement_bit]
  change between s s = _
  rw [between_eq]
  ring

lemma dense_split {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) :
    doubleCut (denseAdj A) s = doubleCut coreAdj s + doubleCut (copyAdj A) s := by
  unfold doubleCut
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  by_cases hb : u.2.1 = v.2.1 <;> simp [denseAdj, coreAdj, copyAdj, hb]

def part {n : ℕ} (s : Vertex n → Bool) (i : Fin n) (b : Bool) : Fin (blockSize n) → Bool :=
  fun x => s (i, b, x)

def coreScore {n : ℕ} (s : Vertex n → Bool) (i : Fin n) : ℕ :=
  between (part s i false) (part s i true)

lemma core_row {n : ℕ} (s : Vertex n → Bool) (i : Fin n) (b : Bool) (x : Fin (blockSize n)) :
    (∑ v : Vertex n, bit (coreAdj (i, b, x) v = true ∧ s (i, b, x) ≠ s v)) =
      ∑ y : Fin (blockSize n), bit (s (i, b, x) ≠ s (i, !b, y)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single (!b)]
    · cases b <;> simp [coreAdj]
    · intro c hc
      have he : b = c := by cases b <;> cases c <;> simp_all
      simp [coreAdj, bit, he]
  · intro j hj
    simp [coreAdj, bit, Ne.symm hj]

lemma core_counts {n : ℕ} (s : Vertex n → Bool) :
    doubleCut coreAdj s = 2 * ∑ i, coreScore s i := by
  change (∑ u : Vertex n, ∑ v : Vertex n, bit (coreAdj u v = true ∧ s u ≠ s v)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun p : Bool × Fin (blockSize n) =>
    ∑ v : Vertex n, bit (coreAdj (_, p) v = true ∧ s (_, p) ≠ s v))]
  simp_rw [core_row, Fintype.sum_bool]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change between (part s i true) (part s i false) +
      between (part s i false) (part s i true) = 2 * coreScore s i
  rw [between_comm (part s i true) (part s i false), coreScore, two_mul]

def representative {n : ℕ} (s : Vertex n → Bool) (b : Bool) : Fin n → Bool :=
  fun i => s (i, b, marker n)

lemma copy_row {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool)
    (i : Fin n) (b : Bool) (x : Fin (blockSize n)) :
    (∑ v : Vertex n, bit (copyAdj A (i, b, x) v = true ∧ s (i, b, x) ≠ s v)) =
      if x = marker n then
        ∑ j : Fin n, bit (A i j = true ∧ representative s b i ≠ representative s b j)
      else 0 := by
  by_cases hx : x = marker n
  · subst x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single b]
    · rw [Fintype.sum_eq_single (marker n)]
      · simp [copyAdj, representative, bit]
        split_ifs with h <;> simp [h]
      · intro y hy
        simp [copyAdj, bit, hy]
    · intro c hc
      simp [copyAdj, bit, Ne.symm hc]
  · simp [copyAdj, bit, hx]

lemma copy_counts {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) :
    doubleCut (copyAdj A) s = doubleCut A (representative s false) +
      doubleCut A (representative s true) := by
  change (∑ u : Vertex n, ∑ v : Vertex n, bit (copyAdj A u v = true ∧ s u ≠ s v)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun p : Bool × Fin (blockSize n) =>
    ∑ v : Vertex n, bit (copyAdj A (_, p) v = true ∧ s (_, p) ≠ s v)), copy_row]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_bool]
  unfold doubleCut
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

lemma side_parts {n : ℕ} (s : Vertex n → Bool) (b : Bool) :
    sideSize s b = ∑ i, (sideSize (part s i false) b + sideSize (part s i true) b) := by
  unfold sideSize
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun p : Bool × Fin (blockSize n) =>
    if s (_, p) = b then (1 : ℕ) else 0), Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

lemma doubleCut_bound {n : ℕ} (A : Fin n → Fin n → Bool) (s : Fin n → Bool) :
    doubleCut A s ≤ n ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℕ) := by
      unfold doubleCut
      gcongr with _ _ _ _
      split <;> omega
    _ = _ := by simp [pow_two]

lemma score_le_sides {n : ℕ} (s : Vertex n → Bool) (i : Fin n) (b : Bool) :
    coreScore s i ≤ blockSize n * (sideSize (part s i false) b + sideSize (part s i true) b) := by
  have hf := side_total (part s i false)
  have ht := side_total (part s i true)
  simp only [Fintype.card_fin] at hf ht
  rw [coreScore, between_eq, Nat.mul_add]
  cases b
  · calc
      _ ≤ sideSize (part s i false) false * blockSize n +
          blockSize n * sideSize (part s i true) false := by gcongr <;> omega
      _ = _ := by ring
  · calc
      _ ≤ blockSize n * sideSize (part s i true) true +
          sideSize (part s i false) true * blockSize n := by gcongr <;> omega
      _ = _ := by ring

lemma core_side_bound {n : ℕ} (s : Vertex n → Bool) (b : Bool) :
    (∑ i, coreScore s i) ≤ blockSize n * sideSize s b := by
  rw [side_parts, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => score_le_sides s i b)

/-- Every pair between the two halves of a block either crosses the cut or stays on one side. -/
lemma core_cross_add_loss {n : ℕ} (s : Vertex n → Bool) (i : Fin n) :
    coreScore s i +
      (sideSize (part s i false) false * sideSize (part s i true) false +
        sideSize (part s i false) true * sideSize (part s i true) true) = blockSize n ^ 2 := by
  rw [coreScore, between_eq]
  calc
    _ = (sideSize (part s i false) false + sideSize (part s i false) true) *
        (sideSize (part s i true) false + sideSize (part s i true) true) := by ring
    _ = _ := by rw [side_total, side_total]; simp [pow_two]

lemma score_bound {n : ℕ} (s : Vertex n → Bool) (i : Fin n) :
    coreScore s i ≤ blockSize n ^ 2 := by
  have := core_cross_add_loss s i
  omega

lemma side_zero_constant {V : Type} [Fintype V] (s : V → Bool) (b : Bool)
    (h : sideSize s b = 0) (x : V) : s x ≠ b := by
  intro he
  have hle : (if s x = b then 1 else 0) ≤ sideSize s b :=
    Finset.single_le_sum (f := fun u => if s u = b then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  simp [he, h] at hle

/-- A block with fewer than one half-size of missing edges must be split by its two halves. -/
lemma score_forces_block {n : ℕ} (s : Vertex n → Bool) (i : Fin n)
    (h : blockSize n ^ 2 < coreScore s i + blockSize n) :
    ∀ b x, s (i, b, x) = if b then !(representative s false i) else representative s false i := by
  let a := sideSize (part s i false) false
  let a' := sideSize (part s i false) true
  let b := sideSize (part s i true) false
  let b' := sideSize (part s i true) true
  let M := blockSize n
  have ha : a + a' = M := by simp [a, a', M, side_total]
  have hb : b + b' = M := by simp [b, b', M, side_total]
  have hl : coreScore s i + (a * b + a' * b') = M ^ 2 := core_cross_add_loss s i
  have hM : 0 < M := by simp [M, blockSize]
  have hsmall : a * b + a' * b' < M := by change M ^ 2 < coreScore s i + M at h; omega
  have haZero : a = 0 ∨ a' = 0 := by
    by_contra! hh
    have h₁ := Nat.mul_le_mul_right b (show 1 ≤ a by omega)
    have h₂ := Nat.mul_le_mul_right b' (show 1 ≤ a' by omega)
    simp only [one_mul] at h₁ h₂
    omega
  have hsplit : (a = 0 ∧ b' = 0) ∨ (a' = 0 ∧ b = 0) := by
    rcases haZero with h0 | h0
    · left
      refine ⟨h0, ?_⟩
      by_contra hb'
      have ht := Nat.mul_le_mul_left a' (show 1 ≤ b' by omega)
      simp only [mul_one] at ht
      omega
    · right
      refine ⟨h0, ?_⟩
      by_contra hb0
      have ht := Nat.mul_le_mul_left a (show 1 ≤ b by omega)
      simp only [mul_one] at ht
      omega
  have constant_of_ne (v c : Bool) (hv : v ≠ c) : v = !c := by
    cases v <;> cases c <;> simp_all
  rcases hsplit with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · have ha₁ (x) : s (i, false, x) = true :=
      constant_of_ne _ false (side_zero_constant _ _ ha0 x)
    have hb₁ (x) : s (i, true, x) = false :=
      constant_of_ne _ true (side_zero_constant _ _ hb0 x)
    intro c x
    cases c <;> simp [representative, ha₁, hb₁]
  · have ha₁ (x) : s (i, false, x) = false :=
      constant_of_ne _ true (side_zero_constant _ _ ha0 x)
    have hb₁ (x) : s (i, true, x) = true :=
      constant_of_ne _ false (side_zero_constant _ _ hb0 x)
    intro c x
    cases c <;> simp [representative, ha₁, hb₁]

lemma dense_bound {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) (b : Bool) :
    doubleCut (denseAdj A) s ≤ 2 * (blockSize n * sideSize s b + n ^ 2) := by
  rw [dense_split, core_counts, copy_counts]
  have hc := core_side_bound s b
  have hf := doubleCut_bound A (representative s false)
  have ht := doubleCut_bound A (representative s true)
  omega

lemma threshold_iff {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) (k : ℕ) :
    (denominator n : ℤ) * (doubleCut (reduceGraph A) s : ℤ) ≤
        2 * numerator n k * sideSize s false * sideSize s true ↔
      2 * (n * blockSize n ^ 2 + 2 * k) * sideSize s false * sideSize s true ≤
        denominator n * doubleCut (denseAdj A) s := by
  have he :
      (doubleCut (reduceGraph A) s : ℤ) + (doubleCut (denseAdj A) s : ℤ) =
        2 * (sideSize s false : ℤ) * (sideSize s true : ℤ) := by
    exact_mod_cast complement_cut A s
  have hmul := congrArg (fun x : ℤ => (denominator n : ℤ) * x) he
  unfold numerator
  constructor
  · intro hs
    suffices hz : 2 * ((n : ℤ) * (blockSize n : ℤ) ^ 2 + 2 * (k : ℤ)) *
        (sideSize s false : ℤ) * (sideSize s true : ℤ) ≤
          (denominator n : ℤ) * (doubleCut (denseAdj A) s : ℤ) by exact_mod_cast hz
    linear_combination hs - hmul
  · intro hs
    have hz : 2 * ((n : ℤ) * (blockSize n : ℤ) ^ 2 + 2 * (k : ℤ)) *
        (sideSize s false : ℤ) * (sideSize s true : ℤ) ≤
          (denominator n : ℤ) * (doubleCut (denseAdj A) s : ℤ) := by exact_mod_cast hs
    linear_combination hz + hmul

/-- The degree bound on block edges rules out a smaller side in a qualifying cut. -/
lemma smaller_side_eq {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b)
    (hsum : a + b = 2 * (n * blockSize n))
    (hbound : 2 * (a * b) ≤ n * (2 * (blockSize n * a + n ^ 2))) :
    a = n * blockSize n := by
  let m := n * blockSize n
  change a + b = 2 * m at hsum
  change a = m
  by_contra hne
  have ham : a < m := by omega
  let r := m - a
  have har : a + r = m := by dsimp [r]; omega
  have hr : 0 < r := by dsimp [r]; omega
  have hb : b = m + r := by omega
  have hexpand : 2 * (a * b) = 2 * (m * a) + 2 * (a * r) := by rw [hb]; ring
  have hcap : n * (2 * (blockSize n * a + n ^ 2)) = 2 * (m * a) + 2 * n ^ 3 := by
    dsimp [m]
    ring
  rw [hexpand, hcap] at hbound
  have hproduct : a + r ≤ a * r + 1 := by
    obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [ha', hr', Nat.succ_eq_add_one, Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le (a' * r')]
  have hm : m = 2 * n ^ 3 + 2 * n := by dsimp [m, blockSize]; ring
  omega

lemma balanced {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → Bool) (s : Vertex n → Bool)
    (hf : 0 < sideSize s false) (ht : 0 < sideSize s true)
    (h : 2 * (sideSize s false * sideSize s true) ≤ n * doubleCut (denseAdj A) s) :
    sideSize s false = n * blockSize n ∧ sideSize s true = n * blockSize n := by
  have hv : Fintype.card (Vertex n) = 2 * (n * blockSize n) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hsum := (side_total s).trans hv
  by_cases hle : sideSize s false ≤ sideSize s true
  · have hbound := h.trans (Nat.mul_le_mul_left n (dense_bound A s false))
    have he := smaller_side_eq hn hf hle hsum hbound
    exact ⟨he, by omega⟩
  · have hbound := h.trans (Nat.mul_le_mul_left n (dense_bound A s true))
    rw [mul_comm (sideSize s false) (sideSize s true)] at hbound
    have he := smaller_side_eq hn ht (by omega) ((add_comm _ _).trans hsum) hbound
    exact ⟨by omega, he⟩

lemma blocks_of_large_cut {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool)
    (h : 2 * (n * blockSize n ^ 2) ≤ doubleCut (denseAdj A) s) :
    ∀ i b x, s (i, b, x) = if b then !(representative s false i) else representative s false i := by
  intro i
  apply score_forces_block
  by_contra! hbad
  have hsum : (∑ j, coreScore s j) + blockSize n ≤ n * blockSize n ^ 2 := by
    calc
      _ = ∑ j : Fin n, (coreScore s j + if j = i then blockSize n else 0) := by
        simp [Finset.sum_add_distrib]
      _ ≤ ∑ _ : Fin n, blockSize n ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · simpa [hj] using hbad
        · simpa [hj] using score_bound s j
      _ = _ := by simp
  have hf := doubleCut_bound A (representative s false)
  have ht := doubleCut_bound A (representative s true)
  rw [dense_split, core_counts, copy_counts] at h
  have hm : blockSize n = 2 * n ^ 2 + 2 := rfl
  omega

lemma doubleCut_flip {n : ℕ} (A : Fin n → Fin n → Bool) (t : Fin n → Bool) :
    doubleCut A (fun i => !(t i)) = doubleCut A t := by
  have h (x y : Bool) : ((!x) ≠ (!y)) ↔ x ≠ y := by cases x <;> cases y <;> decide
  simp only [doubleCut, h]

lemma aligned_side {n : ℕ} (s : Vertex n → Bool) (t : Fin n → Bool)
    (hs : ∀ i b x, s (i, b, x) = if b then !(t i) else t i) (c : Bool) :
    sideSize s c = n * blockSize n := by
  rw [side_parts]
  calc
    _ = ∑ _ : Fin n, blockSize n := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : t i <;> cases c <;> simp [sideSize, part, hs, h]
    _ = _ := by simp

lemma aligned_cut {n : ℕ} (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) (t : Fin n → Bool)
    (hs : ∀ i b x, s (i, b, x) = if b then !(t i) else t i) :
    doubleCut (denseAdj A) s = 2 * (n * blockSize n ^ 2 + doubleCut A t) := by
  have hscore (i : Fin n) : coreScore s i = blockSize n ^ 2 := by
    cases h : t i <;> simp [coreScore, between, part, hs, h, bit, pow_two]
  have hf : representative s false = t := by
    funext i
    simp [representative, hs]
  have ht : representative s true = fun i => !(t i) := by
    funext i
    simp [representative, hs]
  rw [dense_split, core_counts, copy_counts, hf, ht, doubleCut_flip]
  simp [hscore]
  ring

end OMA.P_mo_143516

open OMA.P_mo_143516

theorem OMA.solution : type_of% @OMA.S_mo_143516.main := by
  intro n hn
  have hm : 0 < blockSize n := by simp [blockSize]
  have hd : 0 < denominator n := by unfold denominator; positivity
  have hv : Fintype.card (Vertex n) = 2 * n * (2 * n ^ 2 + 2) := by
    change Fintype.card (Vertex n) = 2 * n * blockSize n
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  refine ⟨hv, hd, ?_⟩
  intro A hA k
  refine ⟨reduce_valid hA, ?_⟩
  constructor
  · rintro ⟨t, hk⟩
    let s : Vertex n → Bool := fun v => if v.2.1 then !(t v.1) else t v.1
    have halign : ∀ i b x, s (i, b, x) = if b then !(t i) else t i := fun _ _ _ => rfl
    have hf := aligned_side s t halign false
    have ht := aligned_side s t halign true
    refine ⟨s, by rw [hf]; positivity, by rw [ht]; positivity, (threshold_iff A s k).mpr ?_⟩
    rw [hf, ht, aligned_cut A s t halign]
    have hscale := Nat.mul_le_mul_left (denominator n * 2) (Nat.add_le_add_left hk (n * blockSize n ^ 2))
    convert hscale using 1 <;> unfold denominator <;> ring
  · rintro ⟨s, hf, ht, h⟩
    have hcut := (threshold_iff A s k).mp h
    have hlay :
        2 * (n * blockSize n ^ 2) * sideSize s false * sideSize s true ≤
          denominator n * doubleCut (denseAdj A) s := by
      refine le_trans ?_ hcut
      gcongr
      omega
    have hratio : 2 * (sideSize s false * sideSize s true) ≤ n * doubleCut (denseAdj A) s := by
      apply le_of_mul_le_mul_left (a := n * blockSize n ^ 2) _ (by positivity)
      have hleft : (n * blockSize n ^ 2) * (2 * (sideSize s false * sideSize s true)) =
          2 * (n * blockSize n ^ 2) * sideSize s false * sideSize s true := by ring
      have hright : (n * blockSize n ^ 2) * (n * doubleCut (denseAdj A) s) =
          denominator n * doubleCut (denseAdj A) s := by unfold denominator; ring
      rw [hleft, hright]
      exact hlay
    obtain ⟨hpf, hpt⟩ := balanced hn A s hf ht hratio
    rw [hpf, hpt] at hcut
    have hc : 2 * (n * blockSize n ^ 2 + 2 * k) ≤ doubleCut (denseAdj A) s := by
      apply le_of_mul_le_mul_left (a := denominator n) _ hd
      calc
        _ = 2 * (n * blockSize n ^ 2 + 2 * k) * (n * blockSize n) * (n * blockSize n) := by
          unfold denominator
          ring
        _ ≤ _ := hcut
    have hbase : 2 * (n * blockSize n ^ 2) ≤ doubleCut (denseAdj A) s := by omega
    let t := representative s false
    have halign := blocks_of_large_cut A s hbase
    rw [aligned_cut A s t halign] at hc
    exact ⟨t, by omega⟩
