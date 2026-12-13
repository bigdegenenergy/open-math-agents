import OMAStatements.S_mo_67506
import Mathlib.Analysis.SpecialFunctions.Exp

open OMA.S_mo_67506

theorem OMA.solution : type_of% @OMA.S_mo_67506.main := by
  intro y hy
  let r : ℝ := Real.pi / y ^ 2
  have hr : 0 < r := div_pos Real.pi_pos (pow_pos hy _)
  let f (j : ℕ) : ℝ := (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le hf ?_ (Real.summable_pow_mul_exp_neg_nat_mul 2 hr)
    intro j
    have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      cases j with
      | zero => norm_num
      | succ j =>
        push_cast
        nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (j : ℝ))
    apply Real.exp_monotone
    calc
      -Real.pi * (j : ℝ) ^ 2 / y ^ 2 = -r * (j : ℝ) ^ 2 := by
        dsimp [r]
        ring
      _ ≤ -r * (j : ℝ) := mul_le_mul_of_nonpos_left hj (neg_nonpos.mpr hr.le)
  have hone : 0 < f 1 := by
    simp only [f, Nat.cast_one, one_pow, one_mul]
    exact Real.exp_pos _
  exact ⟨hs, mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hy _))
    (hs.tsum_pos hf 1 hone)⟩
