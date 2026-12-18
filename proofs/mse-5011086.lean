import OMAStatements.S_mse_5011086

open OMA.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have residue (j : ℕ) : 4 ^ j ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  constructor
  · rintro ⟨k, hk⟩
    let j := k / 2
    have hp : 3 * n + 1 = 4 ^ j := by
      have hcases : k = 2 * j ∨ k = 2 * j + 1 := by dsimp [j]; omega
      rcases hcases with h | h
      · simpa [h, pow_mul] using hk
      · have hmod := (residue j).mul_right 2
        rw [h, pow_succ, pow_mul] at hk
        norm_num at hk
        rw [← hk] at hmod
        norm_num [Nat.ModEq] at hmod
    refine ⟨j, ?_, by omega⟩
    by_contra hj
    have hj' : j ≤ 1 := by omega
    interval_cases j <;> norm_num at hp <;> omega
  · rintro ⟨j, _, rfl⟩
    refine ⟨2 * j, ?_⟩
    rw [pow_mul]
    norm_num
    have hr := residue j
    change 4 ^ j % 3 = 1 at hr
    omega
