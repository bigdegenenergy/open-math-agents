import OMAReductions.R_Transcendental_rlog_pi_transcendental_R1_H2_R1

/-!
# The Wallis tail at cutoff `n²`

The partial Wallis product `W m = ∏ k ∈ Icc 1 m, 4k² / (4k² - 1)` satisfies
`(2m + 1) / (2m + 2) * (π / 2) ≤ W m ≤ π / 2` (Mathlib, `Real.Wallis`). Hence
`0 ≤ log π - log (2 * W m) ≤ 1 / (2m + 1)`, and with `m = n²` the tail is at most `1 / n²`.
-/

namespace OMA.RlogPiTail

/-- The product in the sample is the partial Wallis product of Mathlib. -/
theorem prod_eq (m : ℕ) :
    ∏ k ∈ Finset.Icc 1 m, (4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1) = Real.Wallis.W m := by
  induction m with
  | zero => simp [Real.Wallis.W]
  | succ m ih =>
    have key : (4 * ((m : ℝ) + 1) ^ 2) / (4 * ((m : ℝ) + 1) ^ 2 - 1) =
        (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)) := by
      have h : 4 * ((m : ℝ) + 1) ^ 2 - 1 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) := by ring
      rw [h, div_mul_div_comm]
      congr 1
      ring
    rw [Finset.prod_Icc_succ_top (by omega), ih, Real.Wallis.W_succ]
    congr 1
    push_cast
    exact key

theorem tail (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * n * |Real.log Real.pi - Real.log (2 * ∏ k ∈ Finset.Icc 1 (n ^ 2),
      (4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1))| ≤ 1 := by
  rw [prod_eq]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) < 2 * (n : ℝ) ^ 2 + 1 := by positivity
  have hB : (0 : ℝ) < 2 * (n : ℝ) ^ 2 + 2 := by positivity
  have hwpos : 0 < Real.Wallis.W (n ^ 2) := Real.Wallis.W_pos _
  have h2w : 0 < 2 * Real.Wallis.W (n ^ 2) := by positivity
  have hle : Real.Wallis.W (n ^ 2) ≤ Real.pi / 2 := Real.Wallis.W_le _
  have hge : (2 * (n : ℝ) ^ 2 + 1) / (2 * (n : ℝ) ^ 2 + 2) * (Real.pi / 2) ≤
      Real.Wallis.W (n ^ 2) := by
    have h := Real.Wallis.le_W (n ^ 2)
    push_cast at h
    exact h
  have hlin : (2 * (n : ℝ) ^ 2 + 1) * (Real.pi / 2) ≤
      Real.Wallis.W (n ^ 2) * (2 * (n : ℝ) ^ 2 + 2) := by
    have h := mul_le_mul_of_nonneg_right hge hB.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hB.ne'] at h
  have h0 : 0 ≤ Real.log Real.pi - Real.log (2 * Real.Wallis.W (n ^ 2)) := by
    rw [sub_nonneg]
    exact Real.log_le_log h2w (by linarith)
  have hlog : Real.log Real.pi - Real.log (2 * Real.Wallis.W (n ^ 2)) =
      Real.log (Real.pi / (2 * Real.Wallis.W (n ^ 2))) :=
    (Real.log_div Real.pi_pos.ne' h2w.ne').symm
  have h1 : Real.log (Real.pi / (2 * Real.Wallis.W (n ^ 2))) ≤
      Real.pi / (2 * Real.Wallis.W (n ^ 2)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos Real.pi_pos h2w)
  have h4 : Real.pi - 2 * Real.Wallis.W (n ^ 2) ≤
      2 * Real.Wallis.W (n ^ 2) / (2 * (n : ℝ) ^ 2 + 1) := by
    rw [le_div_iff₀ hA]
    nlinarith [hlin]
  have h2 : Real.pi / (2 * Real.Wallis.W (n ^ 2)) ≤ 1 + 1 / (2 * (n : ℝ) ^ 2 + 1) := by
    rw [div_le_iff₀ h2w]
    have e : (1 + 1 / (2 * (n : ℝ) ^ 2 + 1)) * (2 * Real.Wallis.W (n ^ 2)) =
        2 * Real.Wallis.W (n ^ 2) + 2 * Real.Wallis.W (n ^ 2) / (2 * (n : ℝ) ^ 2 + 1) := by
      ring
    rw [e]
    linarith
  have hup : Real.log Real.pi - Real.log (2 * Real.Wallis.W (n ^ 2)) ≤
      1 / (2 * (n : ℝ) ^ 2 + 1) := by
    rw [hlog]
    linarith
  rw [abs_of_nonneg h0]
  calc (n : ℝ) * n * (Real.log Real.pi - Real.log (2 * Real.Wallis.W (n ^ 2)))
      ≤ (n : ℝ) * n * (1 / (2 * (n : ℝ) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one hA]
        nlinarith [sq_nonneg (n : ℝ)]

end OMA.RlogPiTail

theorem OMA.solution : OMA.R_Transcendental_rlog_pi_transcendental_R1_H2_R1.H1 := by
  intro n hn
  exact OMA.RlogPiTail.tail n hn
