import OMAStatements.S_arxiv_2009_05372

open OMA.S_arxiv_2009_05372

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_05372.main := by
  intro n k μ hn hk hk1 hμ
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  let d := 1 - k
  let t := d * (n : ℝ)
  let a := (t + μ - 1) / (2 * d)
  let b := (t + μ + 1 + 2 * k) / (2 * d)
  let p := 1 + 2 / t
  have hd : 0 < d := sub_pos.mpr hk1
  have ht : 0 < t := mul_pos hd hn'
  have hden : 0 < t + 2 := by linarith
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hb : 0 < b := by
    apply div_pos _ (by positivity)
    linarith
  have hnum :
      (1 - k) ^ 2 * (n : ℝ) ^ 2 + (1 - k) * (1 + 2 * k) * n + 2 =
        t ^ 2 + (1 + 2 * k) * t + 2 := by
    dsimp [t, d]
    ring
  have hnt : (n : ℝ) * (1 - k) + 2 = t + 2 := by
    dsimp [t, d]
    ring
  rw [hnum, hnt, div_lt_iff₀ hden]
  unfold shiftedStrauss
  change ((if 0 < a then
      (↑((b + Real.sqrt (b ^ 2 + 4 * a)) / (2 * a)) : WithTop ℝ) else (⊤ : WithTop ℝ)) <
      (p : WithTop ℝ)) ↔ t ^ 2 + (1 + 2 * k) * t + 2 < μ * (t + 2)
  by_cases ha : 0 < a
  · rw [if_pos ha, WithTop.coe_lt_coe]
    let s := Real.sqrt (b ^ 2 + 4 * a)
    let r := (b + s) / (2 * a)
    change r < p ↔ _
    have hs : s ^ 2 = b ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hr : 0 < r := div_pos (by linarith) (by positivity)
    have hre : 2 * a * r = b + s := by
      rw [mul_comm, ← eq_div_iff (by positivity : 2 * a ≠ 0)]
    have hz : a * r ^ 2 - b * r - 1 = 0 := by
      have hh : (2 * a * r - b) ^ 2 = b ^ 2 + 4 * a := by
        rw [hre, add_sub_cancel_left, hs]
      have hf : 4 * a * (a * r ^ 2 - b * r - 1) = 0 := by nlinarith only [hh]
      exact (mul_eq_zero.mp hf).resolve_left (by positivity)
    have hc : 0 < a * p + (a * r - b) := by
      have hcr : (a * r - b) * r = 1 := by nlinarith only [hz]
      have hc0 : 0 < a * r - b := by
        by_contra! hh
        have := mul_nonpos_of_nonpos_of_nonneg hh hr.le
        linarith
      exact add_pos (mul_pos ha hp) hc0
    have hfactor : a * p ^ 2 - b * p - 1 = (p - r) * (a * p + (a * r - b)) := by
      nlinarith only [hz]
    have hscale : 0 < d * t ^ 2 := by positivity
    have heq : (a * p ^ 2 - b * p - 1) * (d * t ^ 2) =
        μ * (t + 2) - (t ^ 2 + (1 + 2 * k) * t + 2) := by
      dsimp only [a, b, p]
      field_simp [hd.ne', ht.ne']
      dsimp only [d]
      ring
    rw [← sub_pos (a := μ * (t + 2)), ← heq, hfactor,
      mul_pos_iff_of_pos_right hscale, mul_pos_iff_of_pos_right hc, sub_pos]
  · rw [if_neg ha]
    have hμt : t + μ - 1 ≤ 0 := by
      have hdiv := (div_le_iff₀ (show 0 < 2 * d by positivity)).mp (le_of_not_gt ha)
      simpa using hdiv
    have hprod := mul_nonpos_of_nonpos_of_nonneg hμt hden.le
    have hkt := mul_nonneg hk ht.le
    have ht2 := sq_nonneg t
    have hf : ¬ t ^ 2 + (1 + 2 * k) * t + 2 < μ * (t + 2) := by
      intro hlt
      nlinarith only [hprod, hkt, ht2, ht, hlt]
    exact iff_of_false (not_lt_of_ge le_top) hf
