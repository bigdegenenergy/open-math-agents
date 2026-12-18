import OMAStatements.S_mse_1542692

open OMA.S_mse_1542692
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, area]
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [add_assoc, one_add_one_eq_two]
      field_simp
      <;> ring
  refine ⟨hsum, (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) 1).2 ?_⟩
  · unfold area
    positivity
  · simp only [hsum]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
