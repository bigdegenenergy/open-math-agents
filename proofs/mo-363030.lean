import OMAStatements.S_mo_363030

open OMA.S_mo_363030

namespace OMA.P_mo_363030

lemma c_nonneg (n q j : ℕ) : 0 ≤ c n q j := by
  unfold c
  positivity

end OMA.P_mo_363030

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x hm hx0 hx1
  simp only [L]
  have hA : 0 ≤ normFactor n m.natAbs * Real.sqrt ((1 - x ^ 2) ^ m.natAbs) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : |(if m < 0 then (1:ℝ) else (-1:ℝ) ^ m.natAbs)| = 1 := by
    split_ifs <;> simp
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hA]
  apply mul_le_mul_of_nonneg_left _ hA
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hc := OMA.P_mo_363030.c_nonneg n m.natAbs j
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc,
    abs_pow, abs_of_nonneg hx0]
  exact mul_le_of_le_one_right hc (pow_le_one₀ hx0 hx1)
