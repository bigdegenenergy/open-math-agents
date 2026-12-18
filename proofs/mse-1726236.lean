import OMAStatements.S_mse_1726236

open OMA.S_mse_1726236

namespace OMA.P_mse_1726236

lemma product_step (n : ℕ) (hn : 0 < n) :
    product n = product (n - 1) *
      (if n.Prime then (1 - 1 / (n : ℚ))⁻¹ else 1) := by
  unfold product
  rw [Finset.prod_range_succ, show n - 1 + 1 = n by omega]

end OMA.P_mse_1726236

open OMA.P_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p _
    by_cases hp : p.Prime
    · rw [if_pos hp]
      have hpq : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      apply inv_pos.mpr
      apply sub_pos.mpr
      exact (div_lt_iff₀ (by linarith : (0 : ℚ) < p)).2 (by simpa using hpq)
    · rw [if_neg hp]
      exact zero_lt_one
  · intro p hp
    rw [product_step p hp.pos, if_pos hp]
    have hpq : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  · intro n hn hp
    rw [product_step n hn, if_neg hp, mul_one]
