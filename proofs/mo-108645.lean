import OMAStatements.S_mo_108645
import Mathlib.Analysis.Normed.Lp.PiLp

open OMA.S_mo_108645
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_108645.main := by
  intro n hn A M
  have column_le (j : Fin n) : colNorm A j ≤ M :=
    Finset.le_sup' (colNorm A) (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (colNorm A)
  change M = colNorm A j at hj
  have nonneg : 0 ≤ M := hj.symm ▸ Real.sqrt_nonneg _
  constructor
  · intro x hx
    have norm_eq (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ = l2norm v := by
      simpa only [l2norm, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using
        (PiLp.norm_eq_of_L2 (WithLp.toLp 2 v))
    have product_eq : A.mulVec x = ∑ k : Fin n, x k • (fun i => A i k) := by
      funext i
      simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    calc
      l2norm (A.mulVec x) = ‖WithLp.toLp 2 (A.mulVec x)‖ := (norm_eq _).symm
      _ = ‖∑ k : Fin n, x k • WithLp.toLp 2 (fun i => A i k)‖ := by
        rw [product_eq, WithLp.toLp_sum]
        simp only [WithLp.toLp_smul]
      _ ≤ ∑ k : Fin n, ‖x k • WithLp.toLp 2 (fun i => A i k)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k : Fin n, |x k| * M := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, Real.norm_eq_abs, norm_eq]
        exact mul_le_mul_of_nonneg_left (column_le k) (abs_nonneg _)
      _ = l1norm x * M := (Finset.sum_mul ..).symm
      _ ≤ M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx nonneg
  · refine ⟨Pi.single j 1, ?_, ?_⟩
    · unfold l1norm
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    · rw [Matrix.mulVec_single_one]
      exact hj.symm
