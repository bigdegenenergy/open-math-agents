import OMAStatements.S_mo_291946

open OMA.S_mo_291946 Finset

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  let f : ℕ → ℚ := fun k => ((2 * z).choose k : ℚ)
  change (∑ k ∈ Icc 1 z, f (z - k)) = (4 ^ z - f z) / 2
  have hinterval : Icc 1 z = Ico 1 (z + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hinterval, sum_Ico_reflect f 1 (m := z + 1) (n := z) le_rfl]
  rw [Nat.sub_self, Nat.add_sub_cancel, ← range_eq_Ico]
  have hupper : (∑ k ∈ Ico (z + 1) (2 * z + 1), f k) = ∑ k ∈ range z, f k := by
    calc
      (∑ k ∈ Ico (z + 1) (2 * z + 1), f k) =
          ∑ k ∈ Ico (z + 1) (2 * z + 1), f (2 * z - k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := (mem_Ico.mp hk).2
        simp only [f, Nat.choose_symm (show k ≤ 2 * z by omega)]
      _ = ∑ k ∈ range z, f k := by
        rw [sum_Ico_reflect f (z + 1) (n := 2 * z) le_rfl, Nat.sub_self, range_eq_Ico]
        rw [show 2 * z + 1 - (z + 1) = z by omega]
  have htotal : (∑ k ∈ range (2 * z + 1), f k) = (2 : ℚ) ^ (2 * z) := by
    dsimp only [f]
    exact_mod_cast Nat.sum_range_choose (2 * z)
  have hsplit := sum_range_add_sum_Ico f (show z + 1 ≤ 2 * z + 1 by omega)
  rw [sum_range_succ, hupper, htotal, pow_mul] at hsplit
  norm_num at hsplit
  linarith
