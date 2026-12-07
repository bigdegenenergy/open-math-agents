import OMAStatements.S_oeis_a003440

open OMA.S_oeis_a003440

namespace OMA.P_oeis_a003440

def NT : List Bool → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | x :: y :: z :: t => ¬ (x = y ∧ y = z) ∧ NT (y :: z :: t)

theorem NT_iff : ∀ l : List Bool, NT l ↔
    ∀ i (h : i + 2 < l.length), ¬ (l[i] = l[i+1] ∧ l[i+1] = l[i+2])
  | [] => by simp [NT]
  | [x] => by simp [NT]
  | [x, y] => by simp [NT]
  | x :: y :: z :: t => by
    rw [NT, NT_iff (y :: z :: t)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => exact h i (by simp at hi ⊢; omega)
    · intro h
      exact ⟨by simpa using h 0 (by simp), fun i hi => by
        exact h (i+1) (by simp at hi ⊢; omega)⟩

theorem NT_tail (x : Bool) (t : List Bool) (h : NT (x :: t)) : NT t := by
  match t, h with
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: _ :: _ :: _, h => exact h.2

theorem NT_cons_ne (x : Bool) (t : List Bool) (hh : t.head? ≠ some x) (h : NT t) :
    NT (x :: t) := by
  match t, hh, h with
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | y :: z :: t, hh, h =>
    refine ⟨?_, h⟩
    rintro ⟨rfl, -⟩
    simp at hh

theorem NT_cons_cons (x : Bool) (t : List Bool) (hh : t.head? ≠ some x) (h : NT t) :
    NT (x :: x :: t) := by
  match t, hh, h with
  | [], _, _ => trivial
  | z :: t, hh, h =>
    refine ⟨?_, NT_cons_ne x _ hh h⟩
    rintro ⟨-, rfl⟩
    simp at hh

def S (x y : ℕ) (b : Bool) : Set (List Bool) :=
  {l | NT l ∧ l.count b = x ∧ l.count (!b) = y ∧ l.head? ≠ some (!b)}

theorem mem_S {x y : ℕ} {b : Bool} {l : List Bool} :
    l ∈ S x y b ↔ NT l ∧ l.count b = x ∧ l.count (!b) = y ∧ l.head? ≠ some (!b) := Iff.rfl

theorem S_zero (y : ℕ) (b : Bool) : (S 0 y b).encard = if y = 0 then 1 else 0 := by
  have hsub : S 0 y b ⊆ {[]} := by
    intro l hl
    rw [mem_S] at hl
    obtain ⟨-, h1, -, h3⟩ := hl
    match l, h1, h3 with
    | [], _, _ => rfl
    | c :: t, h1, h3 =>
      exfalso
      cases b <;> cases c <;> simp at h1 h3
  split_ifs with hy
  · subst hy
    have : S 0 0 b = {[]} := by
      apply Set.Subset.antisymm hsub
      intro l hl
      simp only [Set.mem_singleton_iff] at hl
      subst hl
      exact ⟨trivial, by simp, by simp, by simp⟩
    rw [this, Set.encard_singleton]
  · have : S 0 y b = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro l hl
      have := hsub hl
      simp only [Set.mem_singleton_iff] at this
      subst this
      exact hy (by simpa using hl.2.2.1.symm)
    rw [this, Set.encard_empty]

theorem decomp {x y : ℕ} {b : Bool} {l : List Bool} (hl : l ∈ S (x+1) y b) :
    ∃ t, l = b :: t ∧ NT (b :: t) ∧ t.count b = x ∧ t.count (!b) = y := by
  obtain ⟨h0, h1, h2, h3⟩ := hl
  match l, h0, h1, h2, h3 with
  | [], _, h1, _, _ => simp at h1
  | c :: t, h0, h1, h2, h3 =>
    have hc : c = b := by cases b <;> cases c <;> simp_all
    subst hc
    exact ⟨t, rfl, h0, by simpa using h1, by cases c <;> simpa using h2⟩

theorem S_one (y : ℕ) (b : Bool) : S 1 y b = List.cons b '' S y 0 (!b) := by
  ext l
  constructor
  · intro hl
    obtain ⟨t, rfl, h0, h1, h2⟩ := decomp hl
    refine ⟨t, ⟨NT_tail _ _ h0, h2, by simpa using h1, ?_⟩, rfl⟩
    match t, h1 with
    | [], _ => simp
    | c :: t, h1 => cases b <;> cases c <;> simp_all
  · rintro ⟨t, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine ⟨NT_cons_ne _ _ (by simpa using h3) h0, ?_, ?_, by cases b <;> simp⟩
    · cases b <;> simp_all
    · cases b <;> simp_all

theorem S_two (k y : ℕ) (b : Bool) : S (k+2) y b =
    List.cons b '' S y (k+1) (!b) ∪ (fun t => b :: b :: t) '' S y k (!b) := by
  ext l
  constructor
  · intro hl
    obtain ⟨t, rfl, h0, h1, h2⟩ := decomp hl
    match t, h0, h1, h2 with
    | [], _, h1, _ => simp at h1
    | c :: t, h0, h1, h2 =>
      by_cases hc : c = b
      · subst hc
        right
        refine ⟨t, ⟨NT_tail _ _ (NT_tail _ _ h0), by simpa using h2, by simpa using h1, ?_⟩, rfl⟩
        match t, h0 with
        | [], _ => simp
        | d :: t, h0 =>
          have := h0.1
          cases c <;> cases d <;> simp_all
      · left
        refine ⟨c :: t, ⟨NT_tail _ _ h0, h2, by simpa using h1, by cases b <;> cases c <;> simp_all⟩, rfl⟩
  · rintro (⟨t, ⟨h0, h1, h2, h3⟩, rfl⟩ | ⟨t, ⟨h0, h1, h2, h3⟩, rfl⟩)
    · refine ⟨NT_cons_ne _ _ (by simpa using h3) h0, ?_, ?_, by cases b <;> simp⟩
      · cases b <;> simp_all
      · cases b <;> simp_all
    · refine ⟨NT_cons_cons _ _ (by simpa using h3) h0, ?_, ?_, by cases b <;> simp⟩
      · cases b <;> simp_all
      · cases b <;> simp_all

theorem S_two_disj (k y : ℕ) (b : Bool) :
    Disjoint (List.cons b '' S y (k+1) (!b)) ((fun t => b :: b :: t) '' S y k (!b)) := by
  rw [Set.disjoint_left]
  rintro l ⟨t, ⟨-, -, -, h3⟩, rfl⟩ ⟨t', -, h⟩
  simp only [List.cons.injEq, true_and] at h
  subst h
  simp at h3

def c : ℕ → ℕ → ℕ
  | 0, x => if x = 0 then 1 else 0
  | _+1, 0 => 0
  | m+1, 1 => c m 0
  | m+1, x+2 => c m (x+1) + c m x

theorem c_zero_left (x : ℕ) : c 0 x = if x = 0 then 1 else 0 := by simp [c]
theorem c_succ_zero (m : ℕ) : c (m+1) 0 = 0 := by simp [c]
theorem c_succ_one (m : ℕ) : c (m+1) 1 = c m 0 := by simp [c]
theorem c_succ_two (m x : ℕ) : c (m+1) (x+2) = c m (x+1) + c m x := by simp [c]

theorem c_eq_zero : ∀ m x, x < m → c m x = 0
  | 0, x, h => by omega
  | m+1, 0, _ => c_succ_zero m
  | m+1, 1, h => by rw [c_succ_one]; exact c_eq_zero m 0 (by omega)
  | m+1, x+2, h => by rw [c_succ_two, c_eq_zero m (x+1) (by omega), c_eq_zero m x (by omega)]

theorem c_eq_choose : ∀ m x, m ≤ x → c m x = Nat.choose m (x - m)
  | 0, x, _ => by cases x <;> simp [c]
  | m+1, 0, h => by omega
  | m+1, 1, h => by
    obtain rfl : m = 0 := by omega
    simp [c]
  | m+1, x+2, h => by
    rw [c_succ_two]
    rcases Nat.lt_or_ge x m with hm | hm
    · obtain rfl : m = x + 1 := by omega
      rw [c_eq_choose (x+1) (x+1) le_rfl, c_eq_zero (x+1) x (by omega)]
      simp
    · rw [c_eq_choose m (x+1) (by omega), c_eq_choose m x hm,
        show x + 2 - (m+1) = (x - m) + 1 by omega, show x + 1 - m = (x - m) + 1 by omega,
        Nat.choose_succ_succ]
      ring

def E (K x y : ℕ) : ℕ := ∑ m ∈ Finset.range K, (c m x * c m y + c (m+1) x * c m y)

theorem E_zero (K y : ℕ) (hK : 1 ≤ K) : E K 0 y = if y = 0 then 1 else 0 := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [E, Finset.sum_range_succ']
  simp [c_succ_zero, c_zero_left]

theorem E_one (K y : ℕ) (hK : 2 ≤ K) : E K 1 y = E K y 0 := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
  rw [E, E, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp [c_succ_zero, c_zero_left, c_succ_one]
  ring

theorem shift (K x y : ℕ) (hx : x ≠ 0) (hK : x < K) :
    ∑ m ∈ Finset.range K, c (m+1) x * c (m+1) y = ∑ m ∈ Finset.range K, c m x * c m y := by
  have h1 := Finset.sum_range_succ' (fun m => c m x * c m y) K
  have h2 := Finset.sum_range_succ (fun m => c m x * c m y) K
  have h3 : c 0 x = 0 := by simp [c_zero_left, hx]
  have h4 : c K x = 0 := c_eq_zero K x hK
  simp only [h3, h4, zero_mul, add_zero] at h1 h2
  omega

theorem E_two (K k y : ℕ) (hK : k + 3 ≤ K) : E K (k+2) y = E K y (k+1) + E K y k := by
  unfold E
  rw [← Finset.sum_add_distrib]
  have hs := shift K (k+2) y (by omega) (by omega)
  have : ∀ m ∈ Finset.range K, (c m y * c m (k+1) + c (m+1) y * c m (k+1) +
      (c m y * c m k + c (m+1) y * c m k)) = c (m+1) (k+2) * c m y + c (m+1) (k+2) * c (m+1) y := by
    intro m _
    rw [c_succ_two]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, hs]
  ring

theorem key (n : ℕ) : ∀ x y K (b : Bool), x + y ≤ n → x + y + 2 ≤ K →
    (S x y b).encard = (E K x y : ℕ∞) := by
  induction n with
  | zero =>
    intro x y K b h hK
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    rw [S_zero, E_zero K 0 (by omega)]
    simp
  | succ n ih =>
    intro x y K b h hK
    match x with
    | 0 =>
      rw [S_zero, E_zero K y (by omega)]
      split_ifs <;> simp
    | 1 =>
      rw [S_one, (List.cons_injective).encard_image, ih y 0 K (!b) (by omega) (by omega),
        E_one K y (by omega)]
    | k+2 =>
      rw [S_two, Set.encard_union_eq (S_two_disj k y b), (List.cons_injective).encard_image,
        Function.Injective.encard_image (fun s t h => by simpa using h),
        ih y (k+1) K (!b) (by omega) (by omega), ih y k K (!b) (by omega) (by omega),
        E_two K k y (by omega)]
      push_cast
      rfl

theorem count_ofFn {N : ℕ} (v : Fin N → Bool) :
    (List.ofFn v).count false = (Finset.filter (fun i : Fin N => v i = false) Finset.univ).card := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  simp only [Finset.card, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro i _
  exact eq_comm

theorem toS (n : ℕ) (hn : 0 < n) (v : Fin (2 * n) → Bool) (hv : isValidVector n v) :
    List.ofFn v ∈ S n n false := by
  obtain ⟨h1, h2, h3⟩ := hv
  have hc : (List.ofFn v).count false = n := by rw [count_ofFn, h1]
  refine ⟨?_, hc, ?_, ?_⟩
  · rw [NT_iff]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact h3 ⟨i, by omega⟩ ⟨i+1, by omega⟩ ⟨i+2, by omega⟩ rfl rfl
  · have := List.count_false_add_count_true (List.ofFn v)
    simp only [List.length_ofFn] at this
    simp only [Bool.not_false]
    omega
  · have h0 := h2 ⟨0, by omega⟩ rfl
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simpa using h0

theorem length_of_S {n : ℕ} {l : List Bool} (hl : l ∈ S n n false) : l.length = 2 * n := by
  have := List.count_false_add_count_true l
  rw [hl.2.1, show l.count true = n from hl.2.2.1] at this
  omega

theorem ofS (n : ℕ) (l : List Bool) (hl : l ∈ S n n false) :
    ∃ v : Fin (2 * n) → Bool, isValidVector n v ∧ List.ofFn v = l := by
  have hlen := length_of_S hl
  refine ⟨fun i => l[i.1]'(by rw [hlen]; exact i.2), ?_, ?_⟩
  · have hof : List.ofFn (fun i : Fin (2 * n) => l[i.1]'(by rw [hlen]; exact i.2)) = l := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp
    refine ⟨?_, ?_, ?_⟩
    · rw [← count_ofFn, hof, hl.2.1]
    · intro i hi
      obtain ⟨i, hi'⟩ := i
      simp only at hi ⊢
      subst hi
      have h3 := hl.2.2.2
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen]; exact hi')] at h3
      simpa using h3
    · intro i j k hj hk
      have := (NT_iff l).1 hl.1 i.1 (by rw [hlen]; omega)
      obtain ⟨i, _⟩ := i; obtain ⟨j, _⟩ := j; obtain ⟨k, _⟩ := k
      simp only at hj hk ⊢
      subst hj hk
      exact this
  · apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp

end OMA.P_oeis_a003440

open OMA.P_oeis_a003440

theorem OMA.solution : type_of% @OMA.S_oeis_a003440.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · unfold a
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun u w => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨fun i => i.elim0, ?_⟩⟩⟩
    exact ⟨by simp, fun i => i.elim0, fun i => i.elim0⟩
  · have hcard : a n = (S n n false).ncard := by
      unfold a
      rw [← Nat.card_coe_set_eq]
      apply Nat.card_congr
      refine Equiv.ofBijective (fun v => ⟨List.ofFn v.1, toS n hn v.1 v.2⟩) ⟨?_, ?_⟩
      · intro u w h
        exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
      · rintro ⟨l, hl⟩
        obtain ⟨v, hv, rfl⟩ := ofS n l hl
        exact ⟨⟨v, hv⟩, rfl⟩
    have hE : (S n n false).ncard = E (2 * n + 2) n n := by
      rw [Set.ncard_def, key (n + n) n n (2 * n + 2) false le_rfl (by omega)]
      simp
    rw [hcard, hE]
    set A : ℕ → ℕ := fun k => c k n with hA
    have hA0 : A 0 = 0 := by simp [hA, c_zero_left]; omega
    have hAbig : ∀ m, n < m → A m = 0 := fun m hm => c_eq_zero m n hm
    have hR : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose k (n - k) + if k < n then Nat.choose (k + 1) (n - (k + 1)) else 0) ^ 2
          = (A k + A (k+1)) ^ 2 := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [hA]
      rw [c_eq_choose k n (by omega)]
      split_ifs with h
      · rw [c_eq_choose (k+1) n (by omega)]
      · rw [c_eq_zero (k+1) n (by omega)]
    rw [Finset.sum_congr rfl hR]
    have hT : E (2 * n + 2) n n = ∑ m ∈ Finset.range (n + 1), (A m * A m + A (m+1) * A m) := by
      unfold E
      rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring, Finset.sum_range_add]
      have : ∑ x ∈ Finset.range (n + 1), (c (n + 1 + x) n * c (n + 1 + x) n
          + c (n + 1 + x + 1) n * c (n + 1 + x) n) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [c_eq_zero (n+1+x) n (by omega)]
        simp
      rw [this, add_zero]
    rw [hT]
    have h1 := Finset.sum_range_succ' (fun m => A m ^ 2) (n + 1)
    have h2 := Finset.sum_range_succ (fun m => A m ^ 2) (n + 1)
    simp only [hA0, hAbig (n+1) (by omega)] at h1 h2
    have h3 : ∑ k ∈ Finset.range (n + 1), (A k + A (k+1)) ^ 2 =
        ∑ k ∈ Finset.range (n + 1), A k ^ 2 + 2 * ∑ k ∈ Finset.range (n + 1), A (k+1) * A k
          + ∑ k ∈ Finset.range (n + 1), A (k+1) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have h4 : ∑ m ∈ Finset.range (n + 1), (A m * A m + A (m+1) * A m) =
        ∑ k ∈ Finset.range (n + 1), A k ^ 2 + ∑ k ∈ Finset.range (n + 1), A (k+1) * A k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h3, h4]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2
    omega
