import OMAStatements.S_mo_393175
import Mathlib

open OMA.S_mo_393175

namespace OMA.P_mo_393175

variable {m : ℕ}

lemma two_zero : (2 : ZMod 2) = 0 := by decide

lemma column_zero (i : Coord m) : column i 0 = 0 := by
  refine Prod.ext ?_ (funext fun j => ?_) <;> simp [column]

lemma column_congr (i : Coord m) (a b : ℤ) (h : (a : ZMod 2) = (b : ZMod 2)) :
    column i a = column i b := by
  unfold column
  rw [h]

lemma column_add (i : Coord m) (a b : ℤ) : column i (a + b) = column i a + column i b := by
  refine Prod.ext ?_ (funext fun j => ?_) <;> simp [column, add_mul]

lemma syndrome_apply (x : Point m) : syndrome m x = ∑ i, column i (x i) := rfl

lemma syndrome_single [DecidableEq (Coord m)] (i : Coord m) (z : ℤ) :
    syndrome m (Pi.single i z) = column i z := by
  rw [syndrome_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, column_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma update_eq [DecidableEq (Coord m)] (x : Point m) (i : Coord m) (v : ℤ) :
    Function.update x i v = x + Pi.single i (v - x i) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

lemma syndrome_update [DecidableEq (Coord m)] (x : Point m) (i : Coord m) (v : ℤ) :
    syndrome m (Function.update x i v) + column i (x i) = syndrome m x + column i v := by
  rw [update_eq, map_add, syndrome_single, add_assoc, ← column_add, sub_add_cancel]

lemma cost_update [DecidableEq (Coord m)] (t : Coord m → ℝ) (x : Point m) (i : Coord m) (v : ℤ) :
    cost t (Function.update x i v) + (t i - (x i : ℝ)) ^ 2 = cost t x + (t i - (v : ℝ)) ^ 2 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j => (t j - ((Function.update x i v j : ℤ) : ℝ)) ^ 2) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j => (t j - ((x j : ℤ) : ℝ)) ^ 2) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (t j - ((Function.update x i v j : ℤ) : ℝ)) ^ 2
      = ∑ j ∈ Finset.univ.erase i, (t j - ((x j : ℤ) : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  beta_reduce at h2
  unfold cost
  linarith

lemma nearest_cast (r : ℝ) (b : ℤ) : ((nearest r b : ℤ) : ZMod 2) = (b : ZMod 2) := by
  unfold nearest
  rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, two_zero, zero_mul, add_zero]

lemma nearest_best (r : ℝ) (b z : ℤ) (h : (z : ZMod 2) = (b : ZMod 2)) :
    (r - (nearest r b : ℝ)) ^ 2 ≤ (r - (z : ℝ)) ^ 2 := by
  have hd : (2 : ℤ) ∣ z - b := by
    have h0 : ((z - b : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, h, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (z - b) 2).mp h0
  obtain ⟨k, hk⟩ := hd
  have hz : (z : ℝ) = (b : ℝ) + 2 * (k : ℝ) := by
    have hz' : z = b + 2 * k := by omega
    rw [hz']
    push_cast
    ring
  have hn : ((nearest r b : ℤ) : ℝ) = (b : ℝ) + 2 * ((round ((r - b) / 2) : ℤ) : ℝ) := by
    simp [nearest]
  have h1 := round_le ((r - (b : ℝ)) / 2) k
  have key : |r - ((b : ℝ) + 2 * ((round ((r - b) / 2) : ℤ) : ℝ))|
      ≤ |r - ((b : ℝ) + 2 * (k : ℝ))| := by
    have e1 : r - ((b : ℝ) + 2 * ((round ((r - b) / 2) : ℤ) : ℝ))
        = 2 * ((r - b) / 2 - ((round ((r - b) / 2) : ℤ) : ℝ)) := by ring
    have e2 : r - ((b : ℝ) + 2 * (k : ℝ)) = 2 * ((r - b) / 2 - (k : ℝ)) := by ring
    rw [e1, e2, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  rw [hn, hz]
  exact sq_le_sq.mpr key

lemma better_left (t : Coord m → ℝ) (a b : Option (Point m)) (u : Point m) (c : ℝ)
    (h : a = some u) (hc : cost t u ≤ c) :
    ∃ x, better t a b = some x ∧ cost t x ≤ c := by
  subst h
  cases b with
  | none => exact ⟨u, rfl, hc⟩
  | some y =>
    by_cases hcy : cost t u ≤ cost t y
    · exact ⟨u, by simp [better, hcy], hc⟩
    · exact ⟨y, by simp [better, hcy], le_trans (le_of_lt (not_le.mp hcy)) hc⟩

lemma better_right (t : Coord m → ℝ) (a b : Option (Point m)) (u : Point m) (c : ℝ)
    (h : b = some u) (hc : cost t u ≤ c) :
    ∃ x, better t a b = some x ∧ cost t x ≤ c := by
  subst h
  cases a with
  | none => exact ⟨u, rfl, hc⟩
  | some y =>
    by_cases hcy : cost t y ≤ cost t u
    · exact ⟨y, by simp [better, hcy], le_trans hcy hc⟩
    · exact ⟨u, by simp [better, hcy], hc⟩

lemma better_some (t : Coord m → ℝ) (a b : Option (Point m)) (x : Point m)
    (h : better t a b = some x) : a = some x ∨ b = some x := by
  cases a with
  | none =>
    right
    exact h
  | some u =>
    cases b with
    | none =>
      left
      exact h
    | some y =>
      by_cases hcy : cost t u ≤ cost t y
      · left
        simpa [better, hcy] using h
      · right
        simpa [better, hcy] using h

lemma tabulate_eq (f : Table m) : tabulate f = f := by
  funext s
  simp [tabulate]

lemma via_sound [DecidableEq (Coord m)] (t : Coord m → ℝ) (i : Coord m) (L : List (Coord m))
    (T : Table m) (hi : i ∉ L)
    (iha : ∀ s x, T s = some x → syndrome m x = s ∧ ∀ j, j ∉ L → x j = 0)
    (s : State m) (b : ℤ) (x : Point m)
    (h : (T (s - column i b)).map (fun x => Function.update x i (nearest (t i) b)) = some x) :
    syndrome m x = s ∧ ∀ j, j ∉ i :: L → x j = 0 := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x', hx', rfl⟩ := h
  obtain ⟨hs', hsupp'⟩ := iha _ x' hx'
  have hxi : x' i = 0 := hsupp' i hi
  refine ⟨?_, ?_⟩
  · have h1 := syndrome_update x' i (nearest (t i) b)
    rw [hxi, column_zero, add_zero, hs', column_congr i _ _ (nearest_cast (t i) b),
      sub_add_cancel] at h1
    exact h1
  · intro j hj
    have hji : j ≠ i := fun e => hj (by simp [e])
    rw [Function.update_of_ne hji]
    exact hsupp' j (fun hmem => hj (List.mem_cons_of_mem _ hmem))

lemma via_complete [DecidableEq (Coord m)] (t : Coord m → ℝ) (i : Coord m) (L : List (Coord m))
    (T : Table m) (hi : i ∉ L)
    (iha : ∀ s x, T s = some x → syndrome m x = s ∧ ∀ j, j ∉ L → x j = 0)
    (ihb : ∀ s y, syndrome m y = s → (∀ j, j ∉ L → y j = 0) →
      ∃ x, T s = some x ∧ cost t x ≤ cost t y)
    (s : State m) (b : ℤ) (y : Point m) (hy : syndrome m y = s)
    (hsupp : ∀ j, j ∉ i :: L → y j = 0)
    (hb : (y i : ZMod 2) = (b : ZMod 2)) :
    ∃ u, (T (s - column i b)).map (fun x => Function.update x i (nearest (t i) b)) = some u ∧
      cost t u ≤ cost t y := by
  have h1 := syndrome_update y i 0
  rw [column_zero, add_zero, hy] at h1
  have h2 : syndrome m (Function.update y i 0) = s - column i b := by
    rw [eq_sub_iff_add_eq, ← column_congr i _ _ hb]
    exact h1
  have h3 : ∀ j, j ∉ L → Function.update y i 0 j = 0 := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      simp
    · rw [Function.update_of_ne hji]
      exact hsupp j (by simp [hji, hj])
  obtain ⟨x', hx', hc'⟩ := ihb _ _ h2 h3
  obtain ⟨_, hsupp'⟩ := iha _ _ hx'
  have hxi : x' i = 0 := hsupp' i hi
  refine ⟨Function.update x' i (nearest (t i) b), by simp [hx'], ?_⟩
  have c1 := cost_update t x' i (nearest (t i) b)
  have c2 := cost_update t y i 0
  have c3 := nearest_best (t i) b (y i) hb
  rw [hxi] at c1
  linarith

lemma inv_decode (t : Coord m → ℝ) : ∀ L : List (Coord m), L.Nodup →
    (∀ s x, decode t L s = some x → syndrome m x = s ∧ ∀ j, j ∉ L → x j = 0) ∧
    (∀ s y, syndrome m y = s → (∀ j, j ∉ L → y j = 0) →
      ∃ x, decode t L s = some x ∧ cost t x ≤ cost t y) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨?_, ?_⟩
    · intro s x h
      simp only [decode, List.foldr_nil] at h
      by_cases hs : s = 0
      · rw [if_pos hs] at h
        have hx : (0 : Point m) = x := Option.some.inj h
        subst hx
        subst hs
        exact ⟨map_zero _, fun j _ => rfl⟩
      · rw [if_neg hs] at h
        exact absurd h (by simp)
    · intro s y hy hsupp
      have hy0 : y = 0 := by
        funext j
        exact hsupp j (by simp)
      subst hy0
      have hs : s = 0 := by rw [← hy, map_zero]
      subst hs
      exact ⟨0, by simp [decode], le_refl _⟩
  | cons i L ih =>
    intro hL
    have hi : i ∉ L := (List.nodup_cons.mp hL).1
    obtain ⟨iha, ihb⟩ := ih (List.nodup_cons.mp hL).2
    have hdec : decode t (i :: L) = step t i (decode t L) := by
      simp only [decode, List.foldr_cons, tabulate_eq]
    rw [hdec]
    refine ⟨?_, ?_⟩
    · intro s x h
      simp only [step] at h
      rcases better_some t _ _ x h with h | h
      · exact via_sound t i L _ hi iha s _ x h
      · exact via_sound t i L _ hi iha s _ x h
    · intro s y hy hsupp
      simp only [step]
      have h01 : ∀ q : ZMod 2, q = ((0 : ℤ) : ZMod 2) ∨ q = ((1 : ℤ) : ZMod 2) := by
        rw [Int.cast_zero, Int.cast_one]
        decide
      rcases h01 (y i : ZMod 2) with hb | hb
      · obtain ⟨u, hu, hcu⟩ := via_complete t i L _ hi iha ihb s 0 y hy hsupp hb
        exact better_left t _ _ u _ hu hcu
      · obtain ⟨u, hu, hcu⟩ := via_complete t i L _ hi iha ihb s 1 y hy hsupp hb
        exact better_right t _ _ u _ hu hcu

lemma syndrome_surj (m : ℕ) : Function.Surjective (syndrome m) := by
  rintro ⟨a, v⟩
  refine ⟨(Pi.single (0 : Coord m) ((a.val : ℕ) : ℤ) : Point m) +
    ∑ j : Fin m, ((Pi.single (Pi.single j 1 : Coord m) (((v j).val : ℕ) : ℤ) : Point m) -
      (Pi.single (0 : Coord m) (((v j).val : ℕ) : ℤ) : Point m)), ?_⟩
  rw [map_add, map_sum]
  simp only [map_sub, syndrome_single]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [column, Prod.fst_sum]
  · simp [column, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma index_eq (m : ℕ) : (syndrome m).ker.index = 2 * 2 ^ m := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (syndrome_surj m),
    AddSubgroup.card_top, Nat.card_eq_fintype_card]
  simp [Fintype.card_fun, ZMod.card]

lemma norm_lower (m : ℕ) (x : Point m) (hx : syndrome m x = 0) (hx0 : x ≠ 0) :
    (4 : ℤ) ≤ ∑ i, x i ^ 2 := by
  by_cases hev : ∃ i, x i ≠ 0 ∧ (x i : ZMod 2) = 0
  · obtain ⟨i, hi0, hi2⟩ := hev
    have hd : (2 : ℤ) ∣ x i := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mp hi2
    obtain ⟨k, hk⟩ := hd
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hi0 (by rw [hk]; ring)
    have hk1 : 0 < k ^ 2 := by positivity
    have h4 : 4 ≤ x i ^ 2 := by
      rw [hk]
      nlinarith
    calc (4 : ℤ) ≤ x i ^ 2 := h4
      _ ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ i)
  · push_neg at hev
    have hodd : ∀ i, x i ≠ 0 → (x i : ZMod 2) = 1 := by
      intro i hi
      have h01 : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
      exact h01 _ (hev i hi)
    obtain ⟨S, hS⟩ : ∃ S : Finset (Coord m), S = Finset.univ.filter (fun i => x i ≠ 0) :=
      ⟨_, rfl⟩
    have hsum : syndrome m x = ∑ i ∈ S, ((1 : ZMod 2), i) := by
      rw [syndrome_apply, hS, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x i = 0
      · simp [hi, column_zero]
      · rw [if_pos hi]
        refine Prod.ext ?_ (funext fun j => ?_) <;> simp [column, hodd i hi]
    rw [hsum] at hx
    have hx1 : ((S.card : ℕ) : ZMod 2) = 0 := by
      have h := congrArg Prod.fst hx
      simpa [Prod.fst_sum] using h
    have hx2 : ∑ i ∈ S, i = 0 := by
      have h := congrArg Prod.snd hx
      simpa [Prod.snd_sum] using h
    have hdvd : 2 ∣ S.card := (ZMod.natCast_eq_zero_iff S.card 2).mp hx1
    have hc0 : S.card ≠ 0 := by
      intro hc
      apply hx0
      funext i
      show x i = 0
      by_contra hi
      have hmem : i ∈ S := by
        rw [hS]
        simp [hi]
      rw [Finset.card_eq_zero.mp hc] at hmem
      simp at hmem
    have hc2 : S.card ≠ 2 := by
      intro hc
      obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hc
      rw [hSab, Finset.sum_pair hab] at hx2
      apply hab
      funext j
      have h := congrFun hx2 j
      have hh : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
      exact hh _ _ h
    have hcard : 4 ≤ S.card := by omega
    calc (4 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hcard
      _ = ∑ i, (if x i ≠ 0 then 1 else 0 : ℤ) := by
        rw [hS, Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : x i = 0 <;> simp [hi]
      _ ≤ ∑ i, x i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : x i = 0
        · simp [hi]
        · rw [if_pos hi]
          have hp : 0 < x i ^ 2 := by positivity
          linarith

lemma least (m : ℕ) :
    IsLeast {d : ℤ | ∃ x ∈ (syndrome m).ker, x ≠ 0 ∧ (∑ i, x i ^ 2) = d} 4 := by
  constructor
  · refine ⟨Pi.single (0 : Coord m) 2, ?_, ?_, ?_⟩
    · rw [AddMonoidHom.mem_ker, syndrome_single]
      have h20 : ((2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := by
        rw [Int.cast_zero, Int.cast_ofNat]
        exact two_zero
      rw [column_congr 0 2 0 h20, column_zero]
    · intro h
      have h' := congrFun h 0
      simp at h'
    · rw [Finset.sum_eq_single (0 : Coord m)]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rintro d ⟨x, hx, hx0, rfl⟩
    exact norm_lower m x (AddMonoidHom.mem_ker.mp hx) hx0

end OMA.P_mo_393175

theorem OMA.solution : type_of% @OMA.S_mo_393175.main := by
  intro m n
  have h1 : Fintype.card (Coord m) = 2 ^ m := by
    simp [Fintype.card_fun, ZMod.card]
  have h2 : Fintype.card (State m) = 2 * 2 ^ m := by
    simp [Fintype.card_fun, ZMod.card]
  refine ⟨h1, OMA.P_mo_393175.index_eq m, OMA.P_mo_393175.least m, ?_⟩
  intro order hnd hall
  refine ⟨?_, ?_⟩
  · have huniv : order.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (fun i => List.mem_toFinset.mpr (hall i))
    have hlen : order.length = 2 ^ m := by
      rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ, h1]
    show order.length * Fintype.card (State m) * 2 = 4 * (2 ^ m) ^ 2
    rw [hlen, h2]
    ring
  · intro t
    obtain ⟨iha, ihb⟩ := OMA.P_mo_393175.inv_decode t order hnd
    obtain ⟨x, hx, _⟩ := ihb 0 0 (map_zero _) (fun j _ => rfl)
    refine ⟨x, AddMonoidHom.mem_ker.mpr (iha 0 x hx).1, hx, ?_⟩
    intro y hy
    obtain ⟨x', hx', hc⟩ := ihb 0 y (AddMonoidHom.mem_ker.mp hy)
      (fun j hj => absurd (hall j) hj)
    rw [hx] at hx'
    have hxx : x = x' := Option.some.inj hx'
    rw [hxx]
    exact hc
