import OMAStatements.S_mo_94143

open OMA.S_mo_94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  let r : ℝ := (2 : ℝ)⁻¹
  have step (k : ℕ) :
      (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
    have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [h]
    omega
  have term (k : ℕ) :
      (∏ l ∈ Finset.Icc 1 k, (1 - (1 - r ^ l) ^ (1 : ℕ))) =
        r ^ (k * (k + 1) / 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      change (∏ l ∈ Finset.Icc 1 (k + 1), (1 - (1 - r ^ l) ^ (1 : ℕ))) = _
      rw [Finset.prod_Icc_succ_top (by omega), ih, step k,
        pow_add r (k * (k + 1) / 2) (k + 1)]
      simp only [pow_one, sub_sub_cancel]
  refine ⟨term, ?_⟩
  change Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - r ^ l) ^ (1 : ℕ)))
  simp_rw [term]
  have geo : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num [r, Real.norm_eq_abs])
  refine geo.of_nonneg_of_le (fun k => pow_nonneg (by norm_num [r]) _) ?_
  intro k
  apply pow_le_pow_of_le_one (by norm_num [r]) (by norm_num [r])
  induction k with
  | zero => simp
  | succ k ih =>
    rw [step]
    omega
