import OMAStatements.S_mo_83962

open OMA.S_mo_83962

namespace OMA.P_mo_83962

lemma pascal (n j : ℕ) : ballot (n + 1) (j + 1) = ballot n (j + 1) + ballot n j := by
  cases j with
  | zero =>
    simp [ballot, Nat.choose_succ_succ']
    <;> ring
  | succ j =>
    simp [ballot, Nat.choose_succ_succ', Nat.cast_add]
    <;> ring

noncomputable def B {K : Type} [Field K] (q : K) (n k : ℕ) : K :=
  ∑ j ∈ Finset.range (k + 1), (ballot n j : K) * q ^ j

@[simp] lemma B_zero {K : Type} [Field K] (q : K) (n : ℕ) : B q n 0 = 1 := by
  simp [B, ballot]

lemma B_succ {K : Type} [Field K] (q : K) (n k : ℕ) :
    B q (n + 1) (k + 1) = B q n (k + 1) + q * B q n k := by
  unfold B
  rw [Finset.sum_range_succ' (fun j => (ballot (n + 1) j : K) * q ^ j) (k + 1),
    Finset.sum_range_succ' (fun j => (ballot n j : K) * q ^ j) (k + 1)]
  have h (j : ℕ) : (ballot (n + 1) (j + 1) : K) * q ^ (j + 1) =
      (ballot n (j + 1) : K) * q ^ (j + 1) + q * ((ballot n j : K) * q ^ j) := by
    rw [pascal, Int.cast_add, pow_succ]
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [ballot]
  <;> ring

lemma B_mid {K : Type} [Field K] (q : K) (k : ℕ) :
    B q (2 * k + 1) (k + 1) = B q (2 * k + 1) k := by
  unfold B
  rw [Finset.sum_range_succ]
  have h : ballot (2 * k + 1) (k + 1) = 0 := by
    simp [ballot, Nat.choose_symm_half]
  simp [h]

end OMA.P_mo_83962

open OMA.P_mo_83962

theorem OMA.solution : type_of% @OMA.S_mo_83962.main := by
  intro K _ _ q hq n
  change ∀ k : ℕ, 2 * k ≤ n →
    P q n (k : ℤ) = (if 2 * k = n then 1 else (1 + q) / 2) *
      (q⁻¹) ^ (n - k) * B q n k
  have hcoef : (1 / 2 : K) * (1 + q⁻¹) = (1 + q) / 2 * q⁻¹ := by
    field_simp <;> ring
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simp [P]
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      cases n with
      | zero =>
        simpa [P] using hcoef
      | succ n =>
        have hp : P q (n + 1) (-1) = 0 := by rw [P]; norm_num
        rw [P]
        simp only [Nat.cast_zero, zero_sub, if_neg (by omega : ¬ (0 : ℤ) < 0),
          if_pos (by omega : 2 * (0 : ℤ) + 2 ≤ ((n + 1 : ℕ) : ℤ) + 1), hp, mul_zero, zero_add]
        rw [if_pos (by omega : (2 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) + 1)]
        have h := ih 0 (by omega)
        simp only [Nat.cast_zero] at h
        rw [h]
        simp [pow_succ]
        <;> ring
    | succ k =>
      have hl := ih k (by omega : 2 * k ≤ n)
      have hleft : 2 * k ≠ n := by omega
      simp only [if_neg hleft] at hl
      have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hnonneg : ¬ ((k + 1 : ℕ) : ℤ) < 0 := by omega
      have hexp : n + 1 - (k + 1) = n - k := by omega
      rw [P, if_neg hnonneg, hcast, hexp, B_succ]
      by_cases hd : 2 * (k + 1) = n + 1
      · have hn : n = 2 * k + 1 := by omega
        simp only [if_pos hd,
          if_neg (by omega : ¬ 2 * ((k + 1 : ℕ) : ℤ) + 2 ≤ (n : ℤ) + 1),
          if_neg (by omega : ¬ 2 * ((k + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1),
          if_pos (by omega : 2 * ((k + 1 : ℕ) : ℤ) = (n : ℤ) + 1), hl]
        have hb : B q n (k + 1) = B q n k := by
          rw [hn, B_mid]
        rw [hb]
        ring
      · have hr := ih (k + 1) (by omega : 2 * (k + 1) ≤ n)
        have hexp2 : n - k = n - (k + 1) + 1 := by omega
        by_cases hn : 2 * (k + 1) = n
        · simp only [if_neg hd,
            if_neg (by omega : ¬ 2 * ((k + 1 : ℕ) : ℤ) + 2 ≤ (n : ℤ) + 1),
            if_pos (by omega : 2 * ((k + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1),
            hl, hr, if_pos hn, hcoef, hexp2, pow_succ]
          ring
        · simp only [if_neg hd,
            if_pos (by omega : 2 * ((k + 1 : ℕ) : ℤ) + 2 ≤ (n : ℤ) + 1),
            hl, hr, if_neg hn, hexp2, pow_succ]
          ring
