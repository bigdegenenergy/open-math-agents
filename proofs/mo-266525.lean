import OMAStatements.S_mo_266525

open OMA.S_mo_266525

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have recurrence (n : ℕ) (hn : 1 ≤ n) :
      4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) =
        4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hhalf : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hg : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hhalf).ne'
    simp only [a, Nat.cast_add, Nat.cast_one]
    rw [Real.Gamma_add_one hnpos.ne',
      show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one hhalf.ne']
    have hnext : ((n : ℝ) + 1 / 2) + 1 ≠ 0 := by positivity
    field_simp [hg, hhalf.ne', hnext] <;> ring
  have base : a 1 = 4 * (1 : ℝ) ^ 2 * a 1 - 8 / Real.pi := by
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    simp only [a, Nat.cast_one, Real.Gamma_one, add_comm (1 : ℝ) (1 / 2),
      Real.Gamma_add_one hhalf, Real.Gamma_one_half_eq, div_pow, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_pos.ne'] <;> ring
  refine ⟨recurrence, ?_⟩
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    by_cases h : 1 ≤ n
    · rw [Finset.sum_Icc_succ_top hn, ih h, Nat.cast_succ, recurrence n h]
      ring
    · have hz : n = 0 := by omega
      subst n
      simpa only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one] using base
