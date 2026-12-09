import OMAStatements.S_mo_425056

open OMA.S_mo_425056
open Finset

private theorem prefix_pascal (n l : ℕ) :
    (∑ j ∈ range (l+1), ((n+1).choose j : ℂ)) =
      2 * (∑ j ∈ range l, (n.choose j : ℂ)) + (n.choose l : ℂ) := by
  calc
    _ = (∑ j ∈ range l, ((n+1).choose (j+1) : ℂ)) + 1 := by
      rw [sum_range_succ']
      simp
    _ = (∑ j ∈ range l, (n.choose j : ℂ)) +
        (∑ j ∈ range l, (n.choose (j+1) : ℂ)) + 1 := by
      simp only [Nat.choose_succ_succ', Nat.cast_add, sum_add_distrib]
    _ = (∑ j ∈ range l, (n.choose j : ℂ)) +
        (∑ j ∈ range (l+1), (n.choose j : ℂ)) := by
      rw [sum_range_succ']
      simp
      ring
    _ = _ := by rw [sum_range_succ]; ring

private theorem coeff (K k : ℕ) (hk : k ≤ K) :
    (∑ n ∈ range (K+1), (2 : ℂ)^(K-n) * (n.choose k : ℂ)) =
    ∑ j ∈ range (K-k+1), ((K+1).choose j : ℂ) := by
  induction K generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ K ih =>
    rw [sum_range_succ]
    by_cases h : k ≤ K
    · have hpow : (∑ n ∈ range (K+1), (2 : ℂ)^(K.succ-n) * (n.choose k : ℂ)) =
          2 * (∑ n ∈ range (K+1), (2 : ℂ)^(K-n) * (n.choose k : ℂ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        have hn' := mem_range.mp hn
        rw [show K.succ - n = K - n + 1 by omega, pow_succ]
        ring
      rw [hpow, ih k h]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [show K.succ-k+1 = (K-k+1)+1 by omega, prefix_pascal (K+1) (K-k+1)]
      rw [← Nat.choose_symm (show k ≤ K+1 by omega), show K+1-k = K-k+1 by omega]
    · have he : k = K+1 := by omega
      subst k
      have hz : (∑ n ∈ range (K+1), (2 : ℂ)^(K.succ-n) * (n.choose (K+1) : ℂ)) = 0 := by
        apply sum_eq_zero
        intro n hn
        rw [Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
        simp
      rw [hz]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro K s
  unfold formula1 formula3
  let w : ℕ → ℂ := fun k => (-1)^k / ((k : ℂ)+1)^s
  have hsum :
      (∑ n ∈ range (K+1), 1 / (2 : ℂ)^(n+1) *
        ∑ k ∈ range (n+1), (n.choose k : ℂ) * (-1)^k / ((k : ℂ)+1)^s) =
        1 / (2 : ℂ)^(K+1) *
        ∑ k ∈ range (K+1), w k *
          ∑ j ∈ range (K-k+1), ((K+1).choose (K-k-j) : ℂ) := by
    calc
      _ = ∑ n ∈ range (K+1), 1 / (2 : ℂ)^(K+1) *
          ∑ k ∈ range (K+1), ((2 : ℂ)^(K-n) * (n.choose k : ℂ)) * w k := by
        apply sum_congr rfl
        intro n hn
        have hn' := mem_range.mp hn
        have hpad : (∑ k ∈ range (n+1), ((2 : ℂ)^(K-n) * (n.choose k : ℂ)) * w k) =
          ∑ k ∈ range (K+1), ((2 : ℂ)^(K-n) * (n.choose k : ℂ)) * w k := by
          apply sum_subset (range_mono (by omega))
          intro k hk hkn
          have hh : n < k := by
            simp only [mem_range] at hkn
            omega
          rw [Nat.choose_eq_zero_of_lt hh]
          simp
        rw [← hpad, mul_sum, mul_sum]
        apply sum_congr rfl
        intro k hk
        have hp : (2 : ℂ)^(K+1) = (2 : ℂ)^(n+1) * (2 : ℂ)^(K-n) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hp]
        dsimp [w]
        field_simp
      _ = 1 / (2 : ℂ)^(K+1) *
          ∑ k ∈ range (K+1), w k *
            ∑ j ∈ range (K-k+1), ((K+1).choose (K-k-j) : ℂ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl
        intro k hk
        simp_rw [mul_comm (_ * _) (w k)]
        rw [← mul_sum, coeff K k (by have := mem_range.mp hk; omega)]
        have hr := sum_range_reflect (fun j => ((K+1).choose j : ℂ)) (K-k+1)
        simpa using congrArg (fun x : ℂ => w k * x) hr.symm
  rw [hsum, mul_assoc]
