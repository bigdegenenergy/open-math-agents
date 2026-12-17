import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1
import Mathlib

/-!
Greedy covering by translates. Some translate covers a share `card S / card Tset` of any
uncovered set (double counting). So `p` translates with `card Tset ≤ 2 * p * card S` shrink it
by the factor `2 / 3`. Seven rounds shrink it by `128 / 2187 < 1 / 16`, so `7 * ((j + 1) / 2)`
rounds of `j ^ 2` translates cover `Icc 1 (4 ^ j)`. This is at most `4 * j ^ 3` for `7 ≤ j`.
-/

theorem OMA.Cov.greedy (S : Finset ℕ) (Tset : Finset ℤ) (U : Finset ℕ) (hS : S.Nonempty)
    (hfull : ∀ x ∈ U, ∀ y ∈ S, (y : ℤ) - x ∈ Tset)
    (R : Finset ℕ) (hR : R ⊆ U) (hRne : R.Nonempty) :
    ∃ t : ℤ, ∃ C : Finset ℕ, C ⊆ R ∧ (∀ x ∈ C, ∃ y ∈ S, (y : ℤ) = x + t) ∧
      R.card * S.card ≤ C.card * Tset.card := by
  classical
  by_contra hcon
  push Not at hcon
  have hTne : Tset.Nonempty := by
    obtain ⟨x, hx⟩ := hRne
    obtain ⟨y, hy⟩ := hS
    exact ⟨_, hfull x (hR hx) y hy⟩
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := Tset)
    (r := fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t)
  have hlow : R.card * S.card ≤
      ∑ x ∈ R, (Tset.bipartiteAbove (fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t) x).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    have himg : S.image (fun y : ℕ => (y : ℤ) - x) ⊆
        Tset.bipartiteAbove (fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t) x := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_bipartiteAbove]
      exact ⟨hfull x (hR hx) y hy, y, hy, by ring⟩
    calc S.card = (S.image (fun y : ℕ => (y : ℤ) - x)).card := by
          symm
          apply Finset.card_image_of_injective
          intro y z hyz
          have hyz' : (y : ℤ) - x = (z : ℤ) - x := hyz
          omega
      _ ≤ _ := Finset.card_le_card himg
  have hup : ∑ t ∈ Tset, (R.bipartiteBelow (fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t) t).card
      * Tset.card < ∑ _t ∈ Tset, R.card * S.card := by
    apply Finset.sum_lt_sum_of_nonempty hTne
    intro t _
    refine hcon t _ (Finset.filter_subset _ _) ?_
    intro x hx
    rw [Finset.mem_bipartiteBelow] at hx
    exact hx.2
  rw [← Finset.sum_mul, ← hdc, Finset.sum_const, smul_eq_mul, Nat.mul_comm Tset.card] at hup
  exact absurd (Nat.mul_le_mul_right Tset.card hlow) (not_le.mpr hup)

theorem OMA.Cov.shrink (S : Finset ℕ) (Tset : Finset ℤ) (U : Finset ℕ) (hS : S.Nonempty)
    (hfull : ∀ x ∈ U, ∀ y ∈ S, (y : ℤ) - x ∈ Tset) (p : ℕ) (hp : 0 < p)
    (hD : Tset.card ≤ 2 * (p * S.card)) (R : Finset ℕ) (hR : R ⊆ U) :
    ∃ L : List ℤ, L.length ≤ p ∧ ∃ R' : Finset ℕ, R' ⊆ R ∧ 3 * R'.card ≤ 2 * R.card ∧
      ∀ x ∈ R, x ∉ R' → ∃ t ∈ L, ∃ y ∈ S, (y : ℤ) = x + t := by
  classical
  have hs : 0 < S.card := Finset.card_pos.mpr hS
  have hstep : ∀ i : ℕ, ∃ L : List ℤ, L.length ≤ i ∧ ∃ R' : Finset ℕ, R' ⊆ R ∧
      (∀ x ∈ R, x ∉ R' → ∃ t ∈ L, ∃ y ∈ S, (y : ℤ) = x + t) ∧
      (3 * R'.card ≤ 2 * R.card ∨
        2 * (i * (R.card * S.card)) ≤ 3 * (Tset.card * (R.card - R'.card))) := by
    intro i
    induction i with
    | zero => exact ⟨[], le_refl _, R, subset_refl _, fun x hx hx' => absurd hx hx', Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨L, hL, R', hR', hcov, hpot⟩ := ih
      rcases hpot with hhalf | hpot
      · exact ⟨L, by omega, R', hR', hcov, Or.inl hhalf⟩
      · by_cases hhalf : 3 * R'.card ≤ 2 * R.card
        · exact ⟨L, by omega, R', hR', hcov, Or.inl hhalf⟩
        · push Not at hhalf
          have hne : R'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨t, C, hC, hCcov, hCbig⟩ :=
            OMA.Cov.greedy S Tset U hS hfull R' (hR'.trans hR) hne
          refine ⟨t :: L, by simp; omega, R' \ C, Finset.sdiff_subset.trans hR', ?_, Or.inr ?_⟩
          · intro x hx hx'
            by_cases hxC : x ∈ C
            · exact ⟨t, by simp, hCcov x hxC⟩
            · have hxR' : x ∉ R' := fun h => hx' (Finset.mem_sdiff.mpr ⟨h, hxC⟩)
              obtain ⟨t', ht', hy⟩ := hcov x hx hxR'
              exact ⟨t', List.mem_cons_of_mem _ ht', hy⟩
          · have hcard : (R' \ C).card = R'.card - C.card := Finset.card_sdiff_of_subset hC
            have hCle : C.card ≤ R'.card := Finset.card_le_card hC
            have hR'le : R'.card ≤ R.card := Finset.card_le_card hR'
            have hsub : R.card - (R' \ C).card = (R.card - R'.card) + C.card := by omega
            have a2 : 2 * (R.card * S.card) ≤ 3 * (C.card * Tset.card) := by
              calc 2 * (R.card * S.card) = (2 * R.card) * S.card := by ring
                _ ≤ (3 * R'.card) * S.card := Nat.mul_le_mul_right _ (by omega)
                _ = 3 * (R'.card * S.card) := by ring
                _ ≤ 3 * (C.card * Tset.card) := Nat.mul_le_mul_left _ hCbig
            calc 2 * ((i + 1) * (R.card * S.card))
                = 2 * (i * (R.card * S.card)) + 2 * (R.card * S.card) := by ring
              _ ≤ 3 * (Tset.card * (R.card - R'.card)) + 3 * (C.card * Tset.card) :=
                  Nat.add_le_add hpot a2
              _ = 3 * (Tset.card * (R.card - (R' \ C).card)) := by rw [hsub]; ring
  obtain ⟨L, hL, R', hR', hcov, hpot⟩ := hstep p
  refine ⟨L, hL, R', hR', ?_, hcov⟩
  rcases hpot with hhalf | hpot
  · exact hhalf
  · have hR'le : R'.card ≤ R.card := Finset.card_le_card hR'
    have h1 : 2 * (p * (R.card * S.card)) ≤ 3 * (2 * (p * S.card) * (R.card - R'.card)) :=
      hpot.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD))
    have h2 : (2 * (p * S.card)) * R.card ≤ (2 * (p * S.card)) * (3 * (R.card - R'.card)) := by
      calc (2 * (p * S.card)) * R.card = 2 * (p * (R.card * S.card)) := by ring
        _ ≤ 3 * (2 * (p * S.card) * (R.card - R'.card)) := h1
        _ = (2 * (p * S.card)) * (3 * (R.card - R'.card)) := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (by norm_num) (Nat.mul_pos hp hs))
    omega

theorem OMA.Cov.cover (S : Finset ℕ) (Tset : Finset ℤ) (U : Finset ℕ) (hS : S.Nonempty)
    (hfull : ∀ x ∈ U, ∀ y ∈ S, (y : ℤ) - x ∈ Tset) (p : ℕ) (hp : 0 < p)
    (hD : Tset.card ≤ 2 * (p * S.card)) :
    ∀ n : ℕ, ∀ R : Finset ℕ, R ⊆ U → 2 ^ n * R.card < 3 ^ n →
      ∃ L : List ℤ, L.length ≤ n * p ∧ ∀ x ∈ R, ∃ t ∈ L, ∃ y ∈ S, (y : ℤ) = x + t := by
  intro n
  induction n with
  | zero =>
    intro R _ hcard
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    exact ⟨[], by simp, by simp [hR0]⟩
  | succ n ih =>
    intro R hR hcard
    obtain ⟨L1, hL1, R', hR', hsh, hcov⟩ := OMA.Cov.shrink S Tset U hS hfull p hp hD R hR
    have hcard' : 2 ^ n * R'.card < 3 ^ n := by
      rw [pow_succ, pow_succ] at hcard
      have h1 : 2 ^ n * (3 * R'.card) ≤ 2 ^ n * (2 * R.card) := Nat.mul_le_mul_left _ hsh
      have e1 : 2 ^ n * (3 * R'.card) = 3 * (2 ^ n * R'.card) := by ring
      have e2 : 2 ^ n * (2 * R.card) = 2 ^ n * 2 * R.card := by ring
      omega
    obtain ⟨L2, hL2, hcov2⟩ := ih R' (hR'.trans hR) hcard'
    refine ⟨L1 ++ L2, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · intro x hx
      by_cases hx' : x ∈ R'
      · obtain ⟨t, ht, hy⟩ := hcov2 x hx'
        exact ⟨t, List.mem_append_right _ ht, hy⟩
      · obtain ⟨t, ht, hy⟩ := hcov x hx hx'
        exact ⟨t, List.mem_append_left _ ht, hy⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1.H1
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj S hS hdense
  have hN : 0 < 4 ^ j := Nat.pos_of_ne_zero (pow_ne_zero j (by norm_num))
  have hs : 0 < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h, Nat.mul_zero] at hdense
      exact absurd hdense (Nat.not_lt_zero _)
    · exact h
  have hSne : S.Nonempty := Finset.card_pos.mp hs
  have hSmem : ∀ y ∈ S, 1 ≤ y ∧ y ≤ 4 ^ j := fun y hy => Finset.mem_Icc.mp (hS hy)
  have hfull : ∀ x ∈ (Finset.Icc 1 (4 ^ j) : Finset ℕ), ∀ y ∈ S, (y : ℤ) - (x : ℤ) ∈
      (Finset.range (2 * 4 ^ j)).image (fun i : ℕ => (i : ℤ) - ((4 ^ j : ℕ) : ℤ)) := by
    intro x hx y hy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := hSmem y hy
    refine Finset.mem_image.mpr ⟨y + 4 ^ j - x, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hTcard : ((Finset.range (2 * 4 ^ j)).image
      (fun i : ℕ => (i : ℤ) - ((4 ^ j : ℕ) : ℤ))).card ≤ 2 * (j ^ 2 * S.card) := by
    have h1 : ((Finset.range (2 * 4 ^ j)).image
        (fun i : ℕ => (i : ℤ) - ((4 ^ j : ℕ) : ℤ))).card ≤ 2 * 4 ^ j := by
      simpa using Finset.card_image_le (s := Finset.range (2 * 4 ^ j))
        (f := fun i : ℕ => (i : ℤ) - ((4 ^ j : ℕ) : ℤ))
    omega
  have hjpos : 0 < j ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (j + 1) / 2 := ⟨_, rfl⟩
  have hcardR : 2 ^ (7 * m) * (Finset.Icc 1 (4 ^ j)).card < 3 ^ (7 * m) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h1 : 4 ^ j ≤ 16 ^ m := by
      calc 4 ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 16 ^ m := by rw [pow_mul]; norm_num
    calc 2 ^ (7 * m) * 4 ^ j ≤ 2 ^ (7 * m) * 16 ^ m := Nat.mul_le_mul_left _ h1
      _ = 2048 ^ m := by rw [pow_mul, ← mul_pow]; norm_num
      _ < 2187 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = 3 ^ (7 * m) := by rw [pow_mul]; norm_num
  obtain ⟨L, hLlen, hcov⟩ := OMA.Cov.cover S _ (Finset.Icc 1 (4 ^ j)) hSne hfull (j ^ 2) hjpos
    hTcard (7 * m) (Finset.Icc 1 (4 ^ j)) (subset_refl _) hcardR
  have hLle : L.length ≤ 4 * j ^ 3 := by
    have h7 : 7 * m ≤ 4 * j := by omega
    calc L.length ≤ 7 * m * j ^ 2 := hLlen
      _ ≤ 4 * j * j ^ 2 := Nat.mul_le_mul_right _ h7
      _ = 4 * j ^ 3 := by ring
  have hLpos : 0 < L.length := by
    obtain ⟨t, ht, _⟩ := hcov 1 (Finset.mem_Icc.mpr ⟨le_refl _, hN⟩)
    exact List.length_pos_of_mem ht
  have hcov' : ∀ x : ℕ, ∃ i : Fin L.length, x ∈ Finset.Icc 1 (4 ^ j) →
      ∃ y ∈ S, (y : ℤ) = x + L.get i := by
    intro x
    by_cases hx : x ∈ Finset.Icc 1 (4 ^ j)
    · obtain ⟨t, ht, hy⟩ := hcov x hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i, fun _ => hy⟩
    · exact ⟨⟨0, hLpos⟩, fun h => absurd h hx⟩
  choose c hc using hcov'
  refine ⟨fun x => ⟨(c x).val, lt_of_lt_of_le (c x).isLt hLle⟩,
    fun k => if h : k.val < L.length then (L.get ⟨k.val, h⟩ + ((4 ^ j : ℕ) : ℤ)).toNat else 0, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hc x hx
  refine ⟨y, hy, ?_⟩
  have hlt : (c x).val < L.length := (c x).isLt
  show x + (if h : (c x).val < L.length then
    (L.get ⟨(c x).val, h⟩ + ((4 ^ j : ℕ) : ℤ)).toNat else 0) = y + 4 ^ j
  rw [dif_pos hlt]
  have hget : L.get ⟨(c x).val, hlt⟩ = L.get (c x) := rfl
  rw [hget]
  have hx' := Finset.mem_Icc.mp hx
  have hy' := hSmem y hy
  omega
