import OMAStatements.S_mo_337793

open OMA.S_mo_337793 Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  change Tendsto (fun n : ℕ => cos (π / sqrt 5 * goldenRatio ^ (3 * n))) atTop (nhds 1)
  have hcos (n : ℕ) :
      cos (π / sqrt 5 * goldenRatio ^ (3 * n)) =
        cos (π / sqrt 5 * goldenConj ^ (3 * n)) := by
    have hd : 2 ∣ Nat.fib (3 * n) := by
      change Nat.fib 3 ∣ Nat.fib (3 * n)
      exact Nat.fib_dvd 3 (3 * n) (show 3 ∣ 3 * n from ⟨n, rfl⟩)
    obtain ⟨k, hk⟩ := hd
    have hb := Real.coe_fib_eq (3 * n)
    rw [hk, Nat.cast_mul, Nat.cast_ofNat] at hb
    have ha : π / sqrt 5 * goldenRatio ^ (3 * n) =
        π / sqrt 5 * goldenConj ^ (3 * n) + (k : ℝ) * (2 * π) := by
      linear_combination -π * hb
    rw [ha, Real.cos_add_nat_mul_two_pi]
  have hp : |goldenConj ^ 3| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj,
      Real.goldenConj_neg.trans (by norm_num)⟩) (by decide)
  have ht : Tendsto (fun n : ℕ => π / sqrt 5 * goldenConj ^ (3 * n)) atTop (nhds 0) := by
    simpa only [pow_mul, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hp).const_mul (π / sqrt 5)
  have hc : ContinuousAt cos 0 := continuous_cos.continuousAt
  simp only [hcos]
  simpa only [Function.comp_def, cos_zero] using hc.tendsto.comp ht
