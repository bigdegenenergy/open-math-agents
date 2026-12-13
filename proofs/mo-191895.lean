import OMAStatements.S_mo_191895
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_mo_191895

theorem OMA.solution : type_of% @OMA.S_mo_191895.main := by
  intro E _ _ T n hT hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hInv : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hnR).le
  have hOne : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hPow (j : ℕ) : ‖T ^ j‖ ≤ 1 := by
    induction j with
    | zero => simpa only [pow_zero] using hOne
    | succ j ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (by simpa using mul_le_mul ih hT (norm_nonneg _) zero_le_one)
  have hSum : ‖∑ j ∈ Finset.range n, T ^ j‖ ≤ (n : ℝ) := calc
    _ ≤ ∑ j ∈ Finset.range n, ‖T ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hPow j
    _ = _ := by simp
  have hComm : Commute T (∑ j ∈ Finset.range n, T ^ j) :=
    Commute.sum_right _ _ _ fun j _ => (Commute.refl T).pow_right j
  have hTel : (T - 1) * cesaroAvg E T n = ((n : ℝ)⁻¹) • (T ^ n - 1) := by
    rw [cesaroAvg, Algebra.mul_smul_comm, mul_geom_sum]
  refine ⟨?_, ?_, hTel, ?_⟩
  · rw [cesaroAvg, norm_smul, Real.norm_of_nonneg hInv]
    exact (mul_le_mul_of_nonneg_left hSum hInv).trans_eq (inv_mul_cancel₀ hnR.ne')
  · rw [cesaroAvg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hComm.eq]
  · rw [hTel, norm_smul, Real.norm_of_nonneg hInv, div_eq_mul_inv, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hInv
    calc
      ‖T ^ n - 1‖ ≤ ‖T ^ n‖ + ‖(1 : E →L[ℝ] E)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hPow n) hOne
      _ = 2 := one_add_one_eq_two
