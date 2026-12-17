import OMAReductions.R_oeis_a129758_R2

/-!
Take `C = 1024` and `X = 1024 * 4^t * (t+1)`. Mathlib's Chebyshev bound
`Chebyshev.pi_ge` gives `X log 2 - log (X+1) ≤ π(X) log X`. Since
`log X ≤ 7 (t+1)` and `log (X+1) ≤ 2 log X`, this forces
`π(X) > 4 * 4^t + 1 ≥ n + 1`, so the `(n+1)`-th prime (0-indexed) is below `X + 1`.
-/

open Real

theorem OMA.solution : OMA.R_oeis_a129758_R2.H1 := by
  refine ⟨1024, ?_⟩
  intro n _hn t hnt
  obtain ⟨X, hX⟩ : ∃ X, X = 1024 * 4 ^ t * (t + 1) := ⟨_, rfl⟩
  rw [← hX]
  have hF : (1 : ℝ) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
  have hT0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hXr : (X : ℝ) = 1024 * 4 ^ t * ((t : ℝ) + 1) := by
    rw [hX]
    push_cast
    ring
  have hX1 : (1024 : ℝ) ≤ X := by
    rw [hXr]
    nlinarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have e1 : Real.log (1024 * 4 ^ t * ((t : ℝ) + 1)) =
      Real.log 1024 + t * Real.log 4 + Real.log ((t : ℝ) + 1) := by
    rw [Real.log_mul, Real.log_mul, Real.log_pow] <;> positivity
  have e2 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
  have e3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hL : Real.log X ≤ 7 * ((t : ℝ) + 1) := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (t : ℝ) + 1 by positivity)
    have hm : (t : ℝ) * Real.log 2 ≤ t * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hlog2.le hT0
    rw [hXr, e1, e2, e3]
    nlinarith
  have hB : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log X := by
    have h1 : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have hpi := Chebyshev.pi_ge X
  rw [div_le_iff₀ hL0] at hpi
  have hn' : (n : ℝ) ≤ 4 * 4 ^ t := by
    have : n ≤ 4 * 4 ^ t := by rw [pow_succ] at hnt; omega
    exact_mod_cast this
  have key : (n : ℝ) + 1 < (Nat.primeCounting X : ℝ) := by
    by_contra hc
    push_neg at hc
    set P : ℝ := (Nat.primeCounting X : ℝ)
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have hP : P ≤ 4 * 4 ^ t + 1 := by linarith
    have s1 : P * Real.log X ≤ (4 * 4 ^ t + 1) * Real.log X :=
      mul_le_mul_of_nonneg_right hP hL0.le
    have s2 : (4 * 4 ^ t + 1) * Real.log X ≤ (4 * 4 ^ t + 1) * (7 * ((t : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have s3 : (1024 * 4 ^ t * ((t : ℝ) + 1)) * 0.6931471803 ≤
        (1024 * 4 ^ t * ((t : ℝ) + 1)) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2'.le (by positivity)
    have s4 : 1 * ((t : ℝ) + 1) ≤ 4 ^ t * ((t : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    have hXl : (X : ℝ) * Real.log 2 = 1024 * 4 ^ t * ((t : ℝ) + 1) * Real.log 2 := by rw [hXr]
    nlinarith
  have key' : n + 1 < Nat.count Nat.Prime (X + 1) := by
    have : n + 1 < Nat.primeCounting X := by exact_mod_cast key
    exact this
  have h := Nat.nth_lt_of_lt_count key'
  show Nat.nth Nat.Prime (n + 2 - 1) ≤ X
  rw [show n + 2 - 1 = n + 1 by omega]
  omega
