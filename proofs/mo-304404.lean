import OMAStatements.S_mo_304404

open OMA.S_mo_304404
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_304404.main := by
  intro lam α hα hzero hpos
  have hz : (lam 0) ^ (α / 2) = 0 := by
    rw [hzero, Real.zero_rpow (ne_of_gt (div_pos hα (by norm_num)))]
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    let u : ℕ → ℝ := fun k => if k = 0 then 1 else 0
    have heq : spectralFracLap lam α u = spectralFracLap lam α (fun _ => 0) := by
      funext k
      by_cases hk : k = 0
      · subst k
        simp [spectralFracLap, hz]
      · simp [spectralFracLap, u, hk]
    have h := congrFun (hinj heq) 0
    have h10 : (1 : ℝ) = 0 := by simpa [u] using h
    exact one_ne_zero h10
  · intro c hc
    constructor <;> funext k
    all_goals
      by_cases hk : k = 0
      · subst k
        simp [spectralFracLap, spectralGreen, hc]
      · have hp := hpos k (Nat.pos_of_ne_zero hk)
        have hn := ne_of_gt (Real.rpow_pos_of_pos hp (α / 2))
        simp only [spectralFracLap, spectralGreen, if_neg hk, Real.rpow_neg hp.le,
          ← mul_assoc, mul_inv_cancel₀ hn, inv_mul_cancel₀ hn, one_mul]
  · intro k hk
    have hp := hpos k hk
    have hn := Real.rpow_pos_of_pos hp (α / 2)
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hn), Real.rpow_neg hp.le]
    simp [one_div]
