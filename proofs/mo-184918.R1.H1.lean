import OMAReductions.R_mo_184918_R1

/- Credit: @bigdegenenergy. -/

open scoped BigOperators
open OMA.S_mo_184918 (gap)

private theorem reciprocal_le_gap_interval {a b : ℕ} (hb : 0 < b)
    (hgap : Real.sqrt (b : ℝ) ≤ ((b - a : ℕ) : ℝ)) :
    (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ Finset.Ioc a b, 1 / (m : ℝ) ^ (3 / 2 : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  calc
    (1 : ℝ) / (b : ℝ) ≤ ∑ _m ∈ Finset.Ioc a b, 1 / (b : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_one_div]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hbR _)).2
      have hpow : (b : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (b : ℝ) * (b : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add_one (ne_of_gt hbR)]
      rw [hpow, show 1 / (b : ℝ) * (Real.sqrt (b : ℝ) * (b : ℝ)) =
        Real.sqrt (b : ℝ) by field_simp [ne_of_gt hbR] <;> ring]
      exact hgap
    _ ≤ ∑ m ∈ Finset.Ioc a b, 1 / (m : ℝ) ^ (3 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hm
      have hmR : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast (Nat.zero_lt_of_lt ham)
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hmR _)
        (Real.rpow_le_rpow hmR.le (by exact_mod_cast hmb) (by norm_num))

theorem OMA.solution : OMA.R_mo_184918_R1.H1 := by
  classical
  unfold OMA.R_mo_184918_R1.H1
  let p := Nat.nth Nat.Prime
  let w : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ (3 / 2 : ℝ)
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hw : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hw0 (m : ℕ) : 0 ≤ w m := by
    dsimp [w]
    positivity
  -- The consecutive half-open intervals telescope in each finite partial sum.
  have htel (N : ℕ) : (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ioc (p n) (p (n + 1)), w m) =
      ∑ m ∈ Finset.Ioc (p 0) (p N), w m := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        exact Finset.sum_Ioc_consecutive w (hp.monotone (Nat.zero_le N))
          (hp.monotone (Nat.le_succ N))
  apply summable_of_sum_range_le (c := ∑' m, w m)
  · intro n
    split_ifs <;> positivity
  · intro N
    refine le_trans (Finset.sum_le_sum (g := fun n =>
      ∑ m ∈ Finset.Ioc (p n) (p (n + 1)), w m) ?_) ?_
    · intro n _
      split_ifs with h
      · have hb : 0 < p (n + 1) :=
          (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n + 1)).pos
        exact reciprocal_le_gap_interval hb h.2
      · exact Finset.sum_nonneg (fun m _ => hw0 m)
    · rw [htel]
      exact hw.sum_le_tsum _ (fun m _ => hw0 m)
