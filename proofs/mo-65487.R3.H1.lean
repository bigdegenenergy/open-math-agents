import OMAReductions.R_mo_65487_R3

/- Credit: @bigdegenenergy -/

theorem OMA.solution : OMA.R_mo_65487_R3.H1 := by
  intro p k hp hp3
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h : 3 * p ^ k ≤ p ^ (k + 1) := by
      rw [pow_succ, mul_comm (p ^ k) p]
      exact Nat.mul_le_mul_right _ hp3
    omega
