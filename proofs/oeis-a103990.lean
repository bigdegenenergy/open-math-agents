import OMAStatements.S_oeis_a103990

open OMA.S_oeis_a103990

namespace OMA.P_oeis_a103990

def fwdDiff : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, k => f k
  | d + 1, f, k => fwdDiff d f (k + 1) - fwdDiff d f k

lemma fwdDiff_add (d : ℕ) (f g : ℕ → ℚ) (k : ℕ) :
    fwdDiff d (fun x => f x + g x) k = fwdDiff d f k + fwdDiff d g k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_sub (d : ℕ) (f g : ℕ → ℚ) (k : ℕ) :
    fwdDiff d (fun x => f x - g x) k = fwdDiff d f k - fwdDiff d g k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_const_mul (d : ℕ) (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    fwdDiff d (fun x => c * f x) k = c * fwdDiff d f k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_const (d : ℕ) (hd : 1 ≤ d) (c : ℚ) (k : ℕ) :
    fwdDiff d (fun _ => c) k = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    clear hd
    induction d generalizing k with
    | zero => simp [fwdDiff]
    | succ d ih =>
      change fwdDiff (d + 1) (fun _ => c) (k + 1) - fwdDiff (d + 1) (fun _ => c) k = 0
      rw [ih (k + 1), ih k, sub_self]

lemma fwdDiff_shift (d : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    fwdDiff d (fun x => f (x + 1)) k = fwdDiff d f (k + 1) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp only [fwdDiff, ih]

lemma fwdDiff_mul_nat : ∀ (d : ℕ) (f : ℕ → ℚ) (k : ℕ),
    fwdDiff (d + 1) (fun x => (x : ℚ) * f x) k =
      (k : ℚ) * fwdDiff (d + 1) f k + ((d + 1 : ℕ) : ℚ) * fwdDiff d f (k + 1)
  | 0, f, k => by
    simp only [fwdDiff, Nat.cast_zero, zero_add, Nat.cast_one, one_mul]
    push_cast
    ring
  | d + 1, f, k => by
    have h1 := fwdDiff_mul_nat d f (k + 1)
    have h2 := fwdDiff_mul_nat d f k
    change fwdDiff (d + 1) (fun x => (x : ℚ) * f x) (k + 1) -
      fwdDiff (d + 1) (fun x => (x : ℚ) * f x) k = _
    rw [h1, h2]
    simp only [fwdDiff]
    push_cast
    ring

lemma fwdDiff_eq_sum (d : ℕ) (f : ℕ → ℚ) (p : ℕ) :
    fwdDiff d f p =
      ∑ b ∈ Finset.range (d + 1), (d.choose b : ℚ) * (-1 : ℚ) ^ (d - b) * f (p + b) := by
  induction d generalizing p with
  | zero => simp [fwdDiff]
  | succ d ih =>
    change fwdDiff d f (p + 1) - fwdDiff d f p = _
    rw [ih (p + 1), ih p, Finset.sum_range_succ' (fun b => ((d + 1).choose b : ℚ) * (-1 : ℚ) ^ (d + 1 - b) * f (p + b))]
    conv_rhs => rw [Finset.sum_range_succ (fun k => ((d + 1).choose (k + 1) : ℚ) * (-1 : ℚ) ^ (d + 1 - (k + 1)) * f (p + (k + 1)))]
    rw [Finset.sum_range_succ (fun b => (d.choose b : ℚ) * (-1 : ℚ) ^ (d - b) * f (p + 1 + b))]
    rw [Finset.sum_range_succ' (fun b => (d.choose b : ℚ) * (-1 : ℚ) ^ (d - b) * f (p + b))]
    have hchoose :
        ∑ k ∈ Finset.range d, ((d + 1).choose (k + 1) : ℚ) * (-1 : ℚ) ^ (d + 1 - (k + 1)) * f (p + (k + 1)) =
        ∑ k ∈ Finset.range d, (d.choose k : ℚ) * (-1 : ℚ) ^ (d - k) * f (p + 1 + k) -
        ∑ k ∈ Finset.range d, (d.choose (k + 1) : ℚ) * (-1 : ℚ) ^ (d - (k + 1)) * f (p + (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      have hsub1 : d + 1 - (k + 1) = d - k := by omega
      have hsub2 : d - k = (d - (k + 1)) + 1 := by omega
      rw [hsub1, Nat.choose_succ_succ, Nat.cast_add]
      have hp1 : p + (k + 1) = p + 1 + k := by omega
      rw [hp1, hsub2, pow_succ]
      ring
    rw [hchoose]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      Nat.choose_zero_right, Nat.sub_zero, add_zero]
    have hpow : (-1 : ℚ) ^ (d + 1) = -((-1 : ℚ) ^ d) := by rw [pow_succ]; ring
    have hp1d : p + 1 + d = p + (d + 1) := by omega
    rw [hpow, hp1d]
    ring

lemma evalTerm_rec {m : ℤ} (hm : m < -1) (k j : ℕ) :
    evalTerm m k j =
      ((2 * (k : ℚ)) / ((m + 1 : ℤ) : ℚ)) * evalTerm (m + 2) k j -
      ((2 * (j : ℚ)) / ((m + 1 : ℤ) : ℚ)) * evalTerm (m + 1) (k + 1) (j - 1) := by
  by_cases hkj : 0 < k ∨ 0 < j
  · conv_lhs => unfold evalTerm
    rw [if_pos ⟨hm, hkj⟩]
    by_cases hk : 0 < k <;> by_cases hj : 0 < j
    · simp only [hk, ↓reduceIte, hj]
      push_cast
      ring
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [hk, ↓reduceIte, lt_self_iff_false, add_zero, Nat.cast_zero, mul_zero, zero_div,
        zero_mul, sub_zero]
      push_cast
      ring
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [lt_self_iff_false, ↓reduceIte, hj, zero_add, Nat.cast_zero, mul_zero, zero_div,
        zero_mul, zero_sub]
      push_cast
      ring
    · omega
  · have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    conv_lhs => unfold evalTerm
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ -1 := by omega
    simp [hm0, hm1]

lemma fwdDiff_evalTerm_eq_zero_aux (n : ℕ) (m : ℤ) (hn : (-1 - m).toNat = n)
    (j d k : ℕ) (hpos : 0 < m + (j : ℤ) + 2 * (d : ℤ)) :
    fwdDiff d (fun x => evalTerm m x j) k = 0 := by
    by_cases hm : m < -1
    · have hn1 : (-1 - (m + 2)).toNat < n := by omega
      have hn2 : (-1 - (m + 1)).toNat < n := by omega
      have hfn : (fun x => evalTerm m x j) =
          fun (x : ℕ) => ((2 : ℚ) / ((m + 1 : ℤ) : ℚ)) * ((x : ℚ) * evalTerm (m + 2) x j) -
            ((2 * (j : ℚ)) / ((m + 1 : ℤ) : ℚ)) * evalTerm (m + 1) (x + 1) (j - 1) := by
        funext x
        rw [evalTerm_rec hm x j]
        ring
      rw [hfn, fwdDiff_sub, fwdDiff_const_mul, fwdDiff_const_mul,
        fwdDiff_shift d (fun x => evalTerm (m + 1) x (j - 1))]
      have ht1 : fwdDiff d (fun x => (x : ℚ) * evalTerm (m + 2) x j) k = 0 := by
        cases d with
        | zero =>
          simp only [fwdDiff]
          have h0 := fwdDiff_evalTerm_eq_zero_aux (-1 - (m + 2)).toNat (m + 2) rfl j 0 k (by omega)
          simp only [fwdDiff] at h0
          rw [h0, mul_zero]
        | succ d =>
          rw [fwdDiff_mul_nat]
          have ha := fwdDiff_evalTerm_eq_zero_aux (-1 - (m + 2)).toNat (m + 2) rfl j (d + 1) k (by omega)
          have hb := fwdDiff_evalTerm_eq_zero_aux (-1 - (m + 2)).toNat (m + 2) rfl j d (k + 1) (by omega)
          rw [ha, hb]
          ring
      have ht2 : ((2 * (j : ℚ)) / ((m + 1 : ℤ) : ℚ)) *
          fwdDiff d (fun x => evalTerm (m + 1) x (j - 1)) (k + 1) = 0 := by
        by_cases hj : j = 0
        · subst hj; simp
        · have hc := fwdDiff_evalTerm_eq_zero_aux (-1 - (m + 1)).toNat (m + 1) rfl (j - 1) d (k + 1) (by omega)
          rw [hc, mul_zero]
      rw [ht1, ht2]
      ring
    · have hge : -1 ≤ m := by omega
      have hev : ∀ x, evalTerm m x j =
          if m = 0 ∧ j = 0 then (1 : ℚ) else if m = -1 ∧ j = 1 then 2 else 0 := by
        intro x
        unfold evalTerm
        have hnot : ¬ (m < -1 ∧ (0 < x ∨ 0 < j)) := by omega
        rw [if_neg hnot]
      have hconst : (fun x => evalTerm m x j) =
          fun _ => if m = 0 ∧ j = 0 then (1 : ℚ) else if m = -1 ∧ j = 1 then 2 else 0 := by
        funext x; exact hev x
      rw [hconst]
      by_cases h1 : m = 0 ∧ j = 0
      · have hd1 : 1 ≤ d := by omega
        exact fwdDiff_const d hd1 _ k
      · by_cases h2 : m = -1 ∧ j = 1
        · have hd1 : 1 ≤ d := by omega
          exact fwdDiff_const d hd1 _ k
        · simp only [h1, ↓reduceIte, h2]
          clear hpos
          induction d generalizing k with
          | zero => rfl
          | succ d ih => simp [fwdDiff, ih]
termination_by n

lemma fwdDiff_evalTerm_eq_zero (m : ℤ) (j d k : ℕ) (hpos : 0 < m + (j : ℤ) + 2 * (d : ℤ)) :
    fwdDiff d (fun x => evalTerm m x j) k = 0 :=
  fwdDiff_evalTerm_eq_zero_aux (-1 - m).toNat m rfl j d k hpos

def I (m : ℤ) (p r s : ℕ) : ℚ :=
  ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b),
    ((s.choose b * (s - b).choose c : ℕ) : ℚ) *
      ((-1 : ℚ) ^ (s - b - c)) *
      evalTerm (m + (c : ℤ)) (p + b) (r + c)

lemma sum_swap_triangle {α : Type*} [AddCommMonoid α] (s : ℕ) (f : ℕ → ℕ → α) :
    ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b), f b c =
    ∑ c ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1 - c), f b c := by
  have lhs_eq :
      ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b), f b c =
      ∑ x ∈ (Finset.range (s + 1)) ×ˢ (Finset.range (s + 1)),
        if x.1 + x.2 ≤ s then f x.1 x.2 else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hbs : b ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun c _ => rfl)
    ext c
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have rhs_eq :
      ∑ c ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1 - c), f b c =
      ∑ x ∈ (Finset.range (s + 1)) ×ˢ (Finset.range (s + 1)),
        if x.1 + x.2 ≤ s then f x.1 x.2 else 0 := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcs : c ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun b _ => rfl)
    ext b
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [lhs_eq, rhs_eq]

lemma choose_mul_swap (s b c : ℕ) :
    s.choose b * (s - b).choose c = s.choose c * (s - c).choose b := by
  have h1 : s.choose (b + c) * (b + c).choose b = s.choose b * (s - b).choose c := by
    have h := Nat.choose_mul (n := s) (Nat.le_add_right b c)
    rwa [Nat.add_sub_cancel_left] at h
  have h2 : s.choose (b + c) * (b + c).choose c = s.choose c * (s - c).choose b := by
    have h := Nat.choose_mul (n := s) (Nat.le_add_left c b)
    rwa [Nat.add_sub_cancel] at h
  rw [← h1, ← h2, Nat.choose_symm_add]

lemma I_eq_sum_fwdDiff (m : ℤ) (p r s : ℕ) :
    I m p r s =
      ∑ c ∈ Finset.range (s + 1),
        (s.choose c : ℚ) * fwdDiff (s - c) (fun x => evalTerm (m + (c : ℤ)) x (r + c)) p := by
  unfold I
  rw [sum_swap_triangle]
  refine Finset.sum_congr rfl ?_
  intro c hc
  have hcs : c ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hsub : s + 1 - c = s - c + 1 := by omega
  rw [fwdDiff_eq_sum, Finset.mul_sum, hsub]
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hpow : s - b - c = s - c - b := by omega
  rw [choose_mul_swap s b c, hpow]
  push_cast
  ring

lemma I_eq_zero (m : ℤ) (p r s : ℕ) (h : 0 < m + 2 * (s : ℤ) + (r : ℤ)) :
    I m p r s = 0 := by
  rw [I_eq_sum_fwdDiff]
  refine Finset.sum_eq_zero ?_
  intro c hc
  have hcs : c ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hpos : 0 < (m + (c : ℤ)) + ((r + c : ℕ) : ℤ) + 2 * ((s - c : ℕ) : ℤ) := by omega
  rw [fwdDiff_evalTerm_eq_zero (m + (c : ℤ)) (r + c) (s - c) p hpos, mul_zero]

lemma choose_succ_c (s b c : ℕ) (hbs : b ≤ s) :
    (s + 1).choose b * (s + 1 - b).choose (c + 1) * (c + 1) =
      (s + 1) * (s.choose b * (s - b).choose c) := by
  have hsb : s + 1 - b = (s - b) + 1 := by omega
  have h1 : (s - b + 1) * (s - b).choose c = (s - b + 1).choose (c + 1) * (c + 1) :=
    Nat.add_one_mul_choose_eq (s - b) c
  have h2 : s.choose b * (s + 1) = (s + 1).choose b * (s + 1 - b) :=
    Nat.choose_mul_succ_eq s b
  calc
    (s + 1).choose b * (s + 1 - b).choose (c + 1) * (c + 1)
      = (s + 1).choose b * ((s - b + 1).choose (c + 1) * (c + 1)) := by rw [hsb, mul_assoc]
    _ = (s + 1).choose b * ((s - b + 1) * (s - b).choose c) := by rw [h1]
    _ = ((s + 1).choose b * (s + 1 - b)) * (s - b).choose c := by rw [← hsb]; ring
    _ = (s.choose b * (s + 1)) * (s - b).choose c := by rw [h2]
    _ = (s + 1) * (s.choose b * (s - b).choose c) := by ring

lemma choose_succ_b (s b c : ℕ) :
    (s + 1).choose (b + 1) * (s + 1 - (b + 1)).choose c * (b + 1) =
      (s + 1) * (s.choose b * (s - b).choose c) := by
  have h1 : (s + 1) * s.choose b = (s + 1).choose (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq s b
  have hsb : s + 1 - (b + 1) = s - b := by omega
  rw [hsb]
  calc
    (s + 1).choose (b + 1) * (s - b).choose c * (b + 1)
      = ((s + 1).choose (b + 1) * (b + 1)) * (s - b).choose c := by ring
    _ = ((s + 1) * s.choose b) * (s - b).choose c := by rw [h1]
    _ = (s + 1) * (s.choose b * (s - b).choose c) := by ring

lemma sum_c_weight (s : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
      (c : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) * f b c =
    ((s + 1 : ℕ) : ℚ) * ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b),
      ((s.choose b * (s - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s - b - c) * f b (c + 1) := by
  rw [Finset.sum_range_succ (fun b => ∑ c ∈ Finset.range (s + 2 - b),
    (c : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) * f b c)]
  have hlast : ∑ c ∈ Finset.range (s + 2 - (s + 1)),
      (c : ℚ) * (((s + 1).choose (s + 1) * (s + 1 - (s + 1)).choose c : ℕ) : ℚ) *
      (-1 : ℚ) ^ (s + 1 - (s + 1) - c) * f (s + 1) c = 0 := by
    have h1 : s + 2 - (s + 1) = 1 := by omega
    rw [h1, Finset.sum_range_one]
    simp
  rw [hlast, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hbs : b ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hsub : s + 2 - b = (s + 1 - b) + 1 := by omega
  rw [hsub, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl ?_
  intro c _
  have hpow : s + 1 - b - (c + 1) = s - b - c := by omega
  rw [hpow]
  have hch := congrArg (Nat.cast (R := ℚ)) (choose_succ_c s b c hbs)
  push_cast at hch ⊢
  linear_combination (f b (c + 1) * (-1 : ℚ) ^ (s - b - c)) * hch

lemma sum_b_weight (s : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
      (b : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) * f b c =
    ((s + 1 : ℕ) : ℚ) * ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b),
      ((s.choose b * (s - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s - b - c) * f (b + 1) c := by
  rw [Finset.sum_range_succ' (fun b => ∑ c ∈ Finset.range (s + 2 - b),
    (b : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) * f b c)]
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  have hsub : s + 2 - (b + 1) = s + 1 - b := by omega
  rw [hsub]
  refine Finset.sum_congr rfl ?_
  intro c _
  have hpow : s + 1 - (b + 1) - c = s - b - c := by omega
  rw [hpow]
  have hch := congrArg (Nat.cast (R := ℚ)) (choose_succ_b s b c)
  push_cast at hch ⊢
  linear_combination (f (b + 1) c * (-1 : ℚ) ^ (s - b - c)) * hch

lemma I_rec (m : ℤ) (p r s : ℕ) (hm : m + (s : ℤ) < -1) :
    ((m + 1 : ℤ) : ℚ) * I m p r s =
      (2 * (p : ℚ)) * I (m + 2) p r s -
      (2 * (r : ℚ)) * I (m + 1) (p + 1) (r - 1) s -
      (s : ℚ) * I (m + 1) p (r + 1) (s - 1) := by
  cases s with
  | zero =>
    unfold I
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_self,
      Nat.mul_one, Nat.cast_one, pow_zero, mul_one, Int.ofNat_zero, add_zero, Nat.cast_zero,
      zero_mul, sub_zero]
    have hm1 : m < -1 := by omega
    have hrec := evalTerm_rec hm1 p r
    have hden : ((m + 1 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : m + 1 ≠ 0)
    rw [hrec]
    field_simp
  | succ s =>
    have hpoint :
        ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
          (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
          (((m + (c : ℤ) + 1 : ℤ) : ℚ) * evalTerm (m + (c : ℤ)) (p + b) (r + c)) =
        ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
          (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
          ((2 * ((p + b : ℕ) : ℚ)) * evalTerm (m + (c : ℤ) + 2) (p + b) (r + c) -
           (2 * ((r + c : ℕ) : ℚ)) * evalTerm (m + (c : ℤ) + 1) (p + b + 1) (r + c - 1)) := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hbs : b ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      refine Finset.sum_congr rfl ?_
      intro c hc
      have hcs : c ≤ s + 1 - b := by have := Finset.mem_range.mp hc; omega
      have hmc : m + (c : ℤ) < -1 := by omega
      have hden : ((m + (c : ℤ) + 1 : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast (by omega : m + (c : ℤ) + 1 ≠ 0)
      have hrec := evalTerm_rec hmc (p + b) (r + c)
      rw [hrec]
      congr 1
      field_simp
    have hlhs :
        ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
          (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
          (((m + (c : ℤ) + 1 : ℤ) : ℚ) * evalTerm (m + (c : ℤ)) (p + b) (r + c)) =
        ((m + 1 : ℤ) : ℚ) * I m p r (s + 1) +
        ((s + 1 : ℕ) : ℚ) * I (m + 1) p (r + 1) s := by
      have hsplit :
          ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
            (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
            (((m + (c : ℤ) + 1 : ℤ) : ℚ) * evalTerm (m + (c : ℤ)) (p + b) (r + c)) =
          ((m + 1 : ℤ) : ℚ) * I m p r (s + 1) +
          ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
            (c : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
            evalTerm (m + (c : ℤ)) (p + b) (r + c) := by
        unfold I
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro b _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro c _
        push_cast
        ring
      rw [hsplit, sum_c_weight]
      congr 1
      unfold I
      congr 1
      refine Finset.sum_congr rfl ?_
      intro b _
      refine Finset.sum_congr rfl ?_
      intro c _
      have hm1 : m + ((c + 1 : ℕ) : ℤ) = (m + 1) + (c : ℤ) := by omega
      have hr1 : r + (c + 1) = (r + 1) + c := by omega
      rw [hm1, hr1]
    have hrhs :
        ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
          (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
          ((2 * ((p + b : ℕ) : ℚ)) * evalTerm (m + (c : ℤ) + 2) (p + b) (r + c) -
           (2 * ((r + c : ℕ) : ℚ)) * evalTerm (m + (c : ℤ) + 1) (p + b + 1) (r + c - 1)) =
        (2 * (p : ℚ)) * I (m + 2) p r (s + 1) -
        (2 * (r : ℚ)) * I (m + 1) (p + 1) (r - 1) (s + 1) := by
      have hsplit :
          ∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
            (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
            ((2 * ((p + b : ℕ) : ℚ)) * evalTerm (m + (c : ℤ) + 2) (p + b) (r + c) -
             (2 * ((r + c : ℕ) : ℚ)) * evalTerm (m + (c : ℤ) + 1) (p + b + 1) (r + c - 1)) =
          ((2 * (p : ℚ)) * I (m + 2) p r (s + 1) -
           (2 * (r : ℚ)) * I (m + 1) (p + 1) (r - 1) (s + 1)) +
          2 * (∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
            (b : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
            evalTerm (m + (c : ℤ) + 2) (p + b) (r + c)) -
          2 * (∑ b ∈ Finset.range (s + 2), ∑ c ∈ Finset.range (s + 2 - b),
            (c : ℚ) * (((s + 1).choose b * (s + 1 - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s + 1 - b - c) *
            evalTerm (m + (c : ℤ) + 1) (p + b + 1) (r + c - 1)) := by
        unfold I
        simp only [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro b _
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro c _
        have hm2 : m + (c : ℤ) + 2 = (m + 2) + (c : ℤ) := by omega
        have hm1 : m + (c : ℤ) + 1 = (m + 1) + (c : ℤ) := by omega
        have hp1 : p + b + 1 = (p + 1) + b := by omega
        rw [hm2, hm1, hp1]
        by_cases hr0 : r = 0
        · subst hr0
          simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
          push_cast
          ring
        · have hrc : (r - 1) + c = r + c - 1 := by omega
          rw [hrc]
          push_cast
          ring
      rw [hsplit, sum_b_weight, sum_c_weight]
      have hcancel :
          ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b),
            ((s.choose b * (s - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s - b - c) *
            evalTerm (m + (c : ℤ) + 2) (p + (b + 1)) (r + c) =
          ∑ b ∈ Finset.range (s + 1), ∑ c ∈ Finset.range (s + 1 - b),
            ((s.choose b * (s - b).choose c : ℕ) : ℚ) * (-1 : ℚ) ^ (s - b - c) *
            evalTerm (m + ((c + 1 : ℕ) : ℤ) + 1) (p + b + 1) (r + (c + 1) - 1) := by
        refine Finset.sum_congr rfl ?_
        intro b _
        refine Finset.sum_congr rfl ?_
        intro c _
        have hm' : m + ((c + 1 : ℕ) : ℤ) + 1 = m + (c : ℤ) + 2 := by omega
        have hp' : p + b + 1 = p + (b + 1) := by omega
        have hr' : r + (c + 1) - 1 = r + c := by omega
        rw [hm', hp', hr']
      rw [hcancel]
      ring
    rw [hlhs, hrhs] at hpoint
    have hsub : s + 1 - 1 = s := by omega
    rw [hsub]
    linear_combination hpoint

def A1 (r s : ℚ) : ℚ := 4 * s * (s + r - 1) + r * (r - 1)

def C1 (r s : ℚ) : ℚ := -((2 * s + r) ^ 3 + r * (2 * s + r) + 2 * r)

def B2 (r s : ℚ) : ℚ :=
  -(2 * r ^ 4 + 13 * r ^ 3 * s + 30 * r ^ 2 * s ^ 2 - 5 * r ^ 2 * s + 10 * r ^ 2 +
    28 * r * s ^ 3 - 14 * r * s ^ 2 + 20 * r * s + 8 * s ^ 4 - 8 * s ^ 3 + 16 * s ^ 2 + 8 * s)

lemma A_step_poly (r s : ℚ) :
    r * A1 (r - 1) s + 2 * s * A1 (r + 1) (s - 1) = (2 * s + r - 2) * A1 r s := by
  unfold A1
  ring

lemma BC_step_poly (p r s : ℚ) :
    12 * p * (2 * s + r) * A1 r s -
      r * (B2 (r - 1) s + 6 * (p + 1) * C1 (r - 1) s) -
      2 * s * (B2 (r + 1) (s - 1) + 6 * p * C1 (r + 1) (s - 1)) =
    -(2 * s + r - 1) * (B2 r s + 6 * p * C1 r s) := by
  unfold A1 B2 C1
  ring

def A_val (r s : ℕ) : ℚ :=
  if r = 0 ∧ s = 0 then 1
  else if r = 1 ∧ s = 0 then 2
  else (2 : ℚ) ^ r * A1 (r : ℚ) (s : ℚ) / (2 * (s : ℚ) + (r : ℚ) - 1)

lemma A_val_formula (r s : ℕ) (h00 : ¬ (r = 0 ∧ s = 0)) (h10 : ¬ (r = 1 ∧ s = 0)) :
    A_val r s = (2 : ℚ) ^ r * A1 (r : ℚ) (s : ℚ) / (2 * (s : ℚ) + (r : ℚ) - 1) := by
  unfold A_val
  rw [if_neg h00, if_neg h10]

lemma I_A_eq (N r s p : ℕ) (hN : 2 * s + r = N) :
    I (-(2 * (s : ℤ) + (r : ℤ))) p r s = A_val r s := by
  by_cases h00 : r = 0 ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h00
    unfold I A_val
    simp
    unfold evalTerm
    simp
  · by_cases h10 : r = 1 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h10
      unfold I A_val
      simp
      unfold evalTerm
      simp
    · by_cases h01 : r = 0 ∧ s = 1
      · obtain ⟨rfl, rfl⟩ := h01
        have hi : I (-2) p 0 1 =
            - evalTerm (-2) p 0 + evalTerm (-2) (p + 1) 0 + evalTerm (-1) p 1 := by
          unfold I
          simp [Finset.sum_range_succ]
          ring
        have hv1 : evalTerm (-2) p 0 = -2 * (p : ℚ) := by
          rw [evalTerm_rec (by omega)]; unfold evalTerm; simp; ring
        have hv2 : evalTerm (-2) (p + 1) 0 = -2 * ((p : ℚ) + 1) := by
          rw [evalTerm_rec (by omega)]; unfold evalTerm; simp; ring
        have hv3 : evalTerm (-1) p 1 = 2 := by unfold evalTerm; simp
        rw [show -(2 * ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) = (-2 : ℤ) by norm_num, hi, hv1, hv2, hv3]
        unfold A_val A1
        norm_num
        ring
      · by_cases h20 : r = 2 ∧ s = 0
        · obtain ⟨rfl, rfl⟩ := h20
          have hrec := I_rec (-2) p 2 0 (by omega)
          have hz : I 0 p 2 0 = 0 := I_eq_zero 0 p 2 0 (by omega)
          have hm22 : (-2 : ℤ) + 2 = 0 := by norm_num
          have hm21 : (-2 : ℤ) + 1 = -1 := by norm_num
          rw [hm22, hm21, hz] at hrec
          have hprev : I (-1) (p + 1) 1 0 = 2 := by
            have := I_A_eq (2 * 0 + 1) 1 0 (p + 1) rfl
            have h11 : -(2 * ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = (-1 : ℤ) := by norm_num
            rw [h11] at this
            rw [this]
            unfold A_val
            simp
          rw [show (2 - 1 : ℕ) = 1 by norm_num, hprev] at hrec
          push_cast at hrec
          have hiv : I (-2) p 2 0 = 8 := by linarith
          rw [show -(2 * ((0 : ℕ) : ℤ) + ((2 : ℕ) : ℤ)) = (-2 : ℤ) by norm_num, hiv]
          unfold A_val A1
          norm_num
        · have hsr : 2 ≤ s + r := by omega
          have hN3 : 3 ≤ N := by omega
          have hrec := I_rec (-(2 * (s : ℤ) + (r : ℤ))) p r s (by omega)
          have hz : I (-(2 * (s : ℤ) + (r : ℤ)) + 2) p r s = 0 := I_eq_zero _ p r s (by omega)
          rw [hz] at hrec
          have hm1 : ((-(2 * (s : ℤ) + (r : ℤ)) + 1 : ℤ) : ℚ) = -(2 * (s : ℚ) + (r : ℚ) - 1) := by
            push_cast; ring
          rw [hm1] at hrec
          have hsr3 : (3 : ℚ) ≤ 2 * (s : ℚ) + (r : ℚ) := by exact_mod_cast (by omega : 3 ≤ 2 * s + r)
          have hden1 : 2 * (s : ℚ) + (r : ℚ) - 1 ≠ 0 := by linarith
          have hden2 : 2 * (s : ℚ) + (r : ℚ) - 2 ≠ 0 := by linarith
          have ht1 : (2 * (r : ℚ)) * I (-(2 * (s : ℤ) + (r : ℤ)) + 1) (p + 1) (r - 1) s =
              (2 : ℚ) ^ r * ((r : ℚ) * A1 ((r : ℚ) - 1) (s : ℚ)) / (2 * (s : ℚ) + (r : ℚ) - 2) := by
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
              have hN' : 2 * s + (r - 1) < N := by omega
              have hih := I_A_eq (2 * s + (r - 1)) (r - 1) s (p + 1) rfl
              have hm' : -(2 * (s : ℤ) + (r : ℤ)) + 1 = -(2 * (s : ℤ) + ((r - 1 : ℕ) : ℤ)) := by omega
              have h00' : ¬ (r - 1 = 0 ∧ s = 0) := by omega
              have h10' : ¬ (r - 1 = 1 ∧ s = 0) := by omega
              rw [hm', hih, A_val_formula (r - 1) s h00' h10', Nat.cast_sub hr1]
              have hpow : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega]
                rw [pow_succ, mul_comm]
              rw [hpow]
              push_cast
              ring
          have ht2 : (s : ℚ) * I (-(2 * (s : ℤ) + (r : ℤ)) + 1) p (r + 1) (s - 1) =
              (2 : ℚ) ^ r * (2 * (s : ℚ) * A1 ((r : ℚ) + 1) ((s : ℚ) - 1)) / (2 * (s : ℚ) + (r : ℚ) - 2) := by
            by_cases hs0 : s = 0
            · subst hs0; simp
            · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
              have hN' : 2 * (s - 1) + (r + 1) < N := by omega
              have hih := I_A_eq (2 * (s - 1) + (r + 1)) (r + 1) (s - 1) p rfl
              have hm' : -(2 * (s : ℤ) + (r : ℤ)) + 1 = -(2 * ((s - 1 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ)) := by omega
              have h00' : ¬ (r + 1 = 0 ∧ s - 1 = 0) := by omega
              have h10' : ¬ (r + 1 = 1 ∧ s - 1 = 0) := by omega
              rw [hm', hih, A_val_formula (r + 1) (s - 1) h00' h10', Nat.cast_sub hs1, pow_succ]
              push_cast
              ring
          rw [ht1, ht2] at hrec
          rw [A_val_formula r s h00 h10, eq_div_iff hden1]
          have hstep := A_step_poly (r : ℚ) (s : ℚ)
          have hcomb : -(2 * (s : ℚ) + (r : ℚ) - 1) * I (-(2 * (s : ℤ) + (r : ℤ))) p r s =
              -(2 : ℚ) ^ r * ((2 * (s : ℚ) + (r : ℚ) - 2) * A1 (r : ℚ) (s : ℚ)) / (2 * (s : ℚ) + (r : ℚ) - 2) := by
            rw [← hstep, hrec]
            ring
          have hcancel : (2 * (s : ℚ) + (r : ℚ) - 2) *
              (I (-(2 * (s : ℤ) + (r : ℤ))) p r s * (2 * (s : ℚ) + (r : ℚ) - 1)) =
              (2 * (s : ℚ) + (r : ℚ) - 2) * ((2 : ℚ) ^ r * A1 (r : ℚ) (s : ℚ)) := by
            calc
              _ = -(2 * (s : ℚ) + (r : ℚ) - 2) *
                  (-(2 * (s : ℚ) + (r : ℚ) - 1) * I (-(2 * (s : ℤ) + (r : ℤ))) p r s) := by ring
              _ = -(2 * (s : ℚ) + (r : ℚ) - 2) *
                  (-(2 : ℚ) ^ r * ((2 * (s : ℚ) + (r : ℚ) - 2) * A1 (r : ℚ) (s : ℚ)) / (2 * (s : ℚ) + (r : ℚ) - 2)) := by
                    rw [hcomb]
              _ = _ := by field_simp
          exact mul_left_cancel₀ hden2 hcancel
termination_by N

def BC_val (p r s : ℕ) : ℚ :=
  if r = 0 ∧ s = 0 then -2 * (p : ℚ)
  else (2 : ℚ) ^ r * (B2 (r : ℚ) (s : ℚ) + 6 * (p : ℚ) * C1 (r : ℚ) (s : ℚ)) /
    (6 * (2 * (s : ℚ) + (r : ℚ) + 1) * (2 * (s : ℚ) + (r : ℚ)))

lemma BC_val_formula (p r s : ℕ) (h00 : ¬ (r = 0 ∧ s = 0)) :
    BC_val p r s =
      (2 : ℚ) ^ r * (B2 (r : ℚ) (s : ℚ) + 6 * (p : ℚ) * C1 (r : ℚ) (s : ℚ)) /
        (6 * (2 * (s : ℚ) + (r : ℚ) + 1) * (2 * (s : ℚ) + (r : ℚ))) := by
  unfold BC_val
  rw [if_neg h00]

lemma I_BC_eq (N r s p : ℕ) (hN : 2 * s + r = N) :
    I (-(2 * (s : ℤ) + (r : ℤ)) - 2) p r s = BC_val p r s := by
  by_cases h00 : r = 0 ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h00
    unfold I BC_val
    simp
    rw [evalTerm_rec (by omega)]
    unfold evalTerm
    simp
    ring
  · by_cases h10 : r = 1 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h10
      have hrec := I_rec (-3) p 1 0 (by omega)
      have hA : I (-1) p 1 0 = 2 := by
        have := I_A_eq 1 1 0 p rfl
        simpa [A_val] using this
      have hprev : I (-2) (p + 1) 0 0 = -2 * ((p : ℚ) + 1) := by
        have := I_BC_eq 0 0 0 (p + 1) rfl
        simpa [BC_val] using this
      have hres : I (-3) p 1 0 = -2 - 4 * (p : ℚ) := by
        simp only [Nat.cast_one, mul_one, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] at hrec
        rw [show (-3 : ℤ) + 2 = (-1 : ℤ) by norm_num,
            show (-3 : ℤ) + 1 = (-2 : ℤ) by norm_num] at hrec
        rw [hA, hprev] at hrec
        push_cast at hrec
        linarith
      rw [show -(2 * ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) - 2 = (-3 : ℤ) by norm_num, hres]
      unfold BC_val B2 C1
      norm_num
      ring
    · have hN2 : 2 ≤ N := by omega
      have hsr2 : (2 : ℚ) ≤ 2 * (s : ℚ) + (r : ℚ) := by exact_mod_cast (by omega : 2 ≤ 2 * s + r)
      have hrec := I_rec (-(2 * (s : ℤ) + (r : ℤ)) - 2) p r s (by omega)
      have hm1 : ((-(2 * (s : ℤ) + (r : ℤ)) - 2 + 1 : ℤ) : ℚ) = -(2 * (s : ℚ) + (r : ℚ) + 1) := by
        push_cast; ring
      rw [hm1] at hrec
      have hdenD : 2 * (s : ℚ) + (r : ℚ) ≠ 0 := by linarith
      have hdenD1 : 2 * (s : ℚ) + (r : ℚ) - 1 ≠ 0 := by linarith
      have hdenSelf : 6 * (2 * (s : ℚ) + (r : ℚ) + 1) * (2 * (s : ℚ) + (r : ℚ)) ≠ 0 := by nlinarith
      have hdenProd : 6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hdenD) hdenD1
      have hA : (2 * (p : ℚ)) * I (-(2 * (s : ℤ) + (r : ℤ)) - 2 + 2) p r s =
          (2 : ℚ) ^ r * (12 * (p : ℚ) * (2 * (s : ℚ) + (r : ℚ)) * A1 (r : ℚ) (s : ℚ)) /
            (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) := by
        have hia := I_A_eq N r s p hN
        rw [show -(2 * (s : ℤ) + (r : ℤ)) - 2 + 2 = -(2 * (s : ℤ) + (r : ℤ)) by omega, hia,
          A_val_formula r s h00 h10]
        field_simp
        ring
      have ht1 : (2 * (r : ℚ)) * I (-(2 * (s : ℤ) + (r : ℤ)) - 2 + 1) (p + 1) (r - 1) s =
          (2 : ℚ) ^ r * ((r : ℚ) * (B2 ((r : ℚ) - 1) (s : ℚ) + 6 * ((p : ℚ) + 1) * C1 ((r : ℚ) - 1) (s : ℚ))) /
            (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) := by
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hN' : 2 * s + (r - 1) < N := by omega
          have hih := I_BC_eq (2 * s + (r - 1)) (r - 1) s (p + 1) rfl
          have hm' : -(2 * (s : ℤ) + (r : ℤ)) - 2 + 1 = -(2 * (s : ℤ) + ((r - 1 : ℕ) : ℤ)) - 2 := by omega
          have h00' : ¬ (r - 1 = 0 ∧ s = 0) := by omega
          rw [hm', hih, BC_val_formula (p + 1) (r - 1) s h00', Nat.cast_sub hr1]
          have hpow : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          rw [hpow]
          push_cast
          have heq1 : 2 * (s : ℚ) + ((r : ℚ) - 1) + 1 = 2 * (s : ℚ) + (r : ℚ) := by ring
          have heq2 : 2 * (s : ℚ) + ((r : ℚ) - 1) = 2 * (s : ℚ) + (r : ℚ) - 1 := by ring
          rw [heq1, heq2]
          field_simp
      have ht2 : (s : ℚ) * I (-(2 * (s : ℤ) + (r : ℤ)) - 2 + 1) p (r + 1) (s - 1) =
          (2 : ℚ) ^ r * (2 * (s : ℚ) * (B2 ((r : ℚ) + 1) ((s : ℚ) - 1) + 6 * (p : ℚ) * C1 ((r : ℚ) + 1) ((s : ℚ) - 1))) /
            (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) := by
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
          have hN' : 2 * (s - 1) + (r + 1) < N := by omega
          have hih := I_BC_eq (2 * (s - 1) + (r + 1)) (r + 1) (s - 1) p rfl
          have hm' : -(2 * (s : ℤ) + (r : ℤ)) - 2 + 1 = -(2 * ((s - 1 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ)) - 2 := by omega
          have h00' : ¬ (r + 1 = 0 ∧ s - 1 = 0) := by omega
          rw [hm', hih, BC_val_formula p (r + 1) (s - 1) h00', Nat.cast_sub hs1, pow_succ]
          push_cast
          have heq1 : 2 * ((s : ℚ) - 1) + ((r : ℚ) + 1) + 1 = 2 * (s : ℚ) + (r : ℚ) := by ring
          have heq2 : 2 * ((s : ℚ) - 1) + ((r : ℚ) + 1) = 2 * (s : ℚ) + (r : ℚ) - 1 := by ring
          rw [heq1, heq2]
          field_simp
      rw [hA, ht1, ht2] at hrec
      rw [BC_val_formula p r s h00, eq_div_iff hdenSelf]
      have hstep := BC_step_poly (p : ℚ) (r : ℚ) (s : ℚ)
      have hcomb : -(2 * (s : ℚ) + (r : ℚ) + 1) * I (-(2 * (s : ℤ) + (r : ℤ)) - 2) p r s =
          -(2 : ℚ) ^ r * ((2 * (s : ℚ) + (r : ℚ) - 1) * (B2 (r : ℚ) (s : ℚ) + 6 * (p : ℚ) * C1 (r : ℚ) (s : ℚ))) /
            (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) := by
        calc
          _ = (2 : ℚ) ^ r * (12 * (p : ℚ) * (2 * (s : ℚ) + (r : ℚ)) * A1 (r : ℚ) (s : ℚ) -
                (r : ℚ) * (B2 ((r : ℚ) - 1) (s : ℚ) + 6 * ((p : ℚ) + 1) * C1 ((r : ℚ) - 1) (s : ℚ)) -
                2 * (s : ℚ) * (B2 ((r : ℚ) + 1) ((s : ℚ) - 1) + 6 * (p : ℚ) * C1 ((r : ℚ) + 1) ((s : ℚ) - 1))) /
                (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) := by
                  rw [hrec]; ring
          _ = _ := by rw [hstep]; ring
      have hcancel : (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) *
          (I (-(2 * (s : ℤ) + (r : ℤ)) - 2) p r s * (6 * (2 * (s : ℚ) + (r : ℚ) + 1) * (2 * (s : ℚ) + (r : ℚ)))) =
          (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) *
          ((2 : ℚ) ^ r * (B2 (r : ℚ) (s : ℚ) + 6 * (p : ℚ) * C1 (r : ℚ) (s : ℚ))) := by
        calc
          _ = -(6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) *
              (6 * (2 * (s : ℚ) + (r : ℚ))) *
              (-(2 * (s : ℚ) + (r : ℚ) + 1) * I (-(2 * (s : ℤ) + (r : ℤ)) - 2) p r s) := by ring
          _ = -(6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1)) *
              (6 * (2 * (s : ℚ) + (r : ℚ))) *
              (-(2 : ℚ) ^ r * ((2 * (s : ℚ) + (r : ℚ) - 1) * (B2 (r : ℚ) (s : ℚ) + 6 * (p : ℚ) * C1 (r : ℚ) (s : ℚ))) /
                (6 * (2 * (s : ℚ) + (r : ℚ)) * (2 * (s : ℚ) + (r : ℚ) - 1))) := by rw [hcomb]
          _ = _ := by field_simp
      exact mul_left_cancel₀ hdenProd hcancel
termination_by N

end OMA.P_oeis_a103990

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  have hq : (a n : ℚ) / (b n : ℚ) = sqrtPiI0 n := Rat.num_div_den (sqrtPiI0 n)
  rw [hq]
  unfold sqrtPiI0
  have hev0 : evalTerm (-2) 0 0 = 0 := by unfold evalTerm; simp
  have hsum :
      ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1 - b),
        ((n.choose b * (n - b).choose c : ℕ) : ℚ) * ((-1 : ℚ) ^ (n - b - c)) *
        evalTerm ((c : ℤ) - 2 * (n : ℤ) - 2) b c =
      OMA.P_oeis_a103990.I (-2 * (n : ℤ) - 2) 0 0 n := by
    unfold OMA.P_oeis_a103990.I
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro c _
    have hm' : (c : ℤ) - 2 * (n : ℤ) - 2 = -2 * (n : ℤ) - 2 + (c : ℤ) := by omega
    rw [hm', zero_add, zero_add]
  have hbc := OMA.P_oeis_a103990.I_BC_eq (2 * n) 0 n 0 (by omega)
  have hm'' : -(2 * (n : ℤ) + ((0 : ℕ) : ℤ)) - 2 = -2 * (n : ℤ) - 2 := by omega
  rw [hm''] at hbc
  have h00 : ¬ (0 = 0 ∧ n = 0) := by omega
  rw [hev0, hsum, hbc, OMA.P_oeis_a103990.BC_val_formula 0 0 n h00]
  unfold OMA.P_oeis_a103990.B2 OMA.P_oeis_a103990.C1
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  field_simp
  ring
