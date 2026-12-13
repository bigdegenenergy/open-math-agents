import OMAStatements.S_mo_400852
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact

open OMA.S_mo_400852
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_400852.main := by
  intro n k M K p h hK hp hh ε hε
  have hk : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  let δ : ℝ := ε / ((k : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε hk
  have approx : ∀ i, ∃ q : MvPolynomial (Fin n) ℂ, ∀ z ∈ K,
      ‖MvPolynomial.eval z (p i) * (MvPolynomial.eval z q - h i z)‖ ≤ δ := by
    intro i
    obtain ⟨B, hB⟩ := hK.bddAbove_image (MvPolynomial.continuous_eval (p i)).norm.continuousOn
    have hBpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    obtain ⟨q, _, hq⟩ := hh i (δ / max B 1) (div_pos hδ hBpos)
    refine ⟨q, fun z hz => ?_⟩
    have hzB : ‖MvPolynomial.eval z (p i)‖ ≤ max B 1 :=
      (hB ⟨z, hz, rfl⟩).trans (le_max_left B 1)
    rw [norm_mul]
    calc
      _ ≤ max B 1 * ‖MvPolynomial.eval z q - h i z‖ :=
        mul_le_mul_of_nonneg_right hzB (norm_nonneg _)
      _ ≤ δ := ((lt_div_iff₀' hBpos).mp (hq z hz)).le
  choose q hq using approx
  refine ⟨∑ i, p i * q i, ?_, ?_⟩
  · intro z hz
    rw [MvPolynomial.eval_sum]
    simp [MvPolynomial.eval_mul, hp _ z hz]
  · intro z hz
    rw [MvPolynomial.eval_sum, ← Finset.sum_sub_distrib]
    simp only [MvPolynomial.eval_mul, ← mul_sub]
    calc
      _ ≤ ∑ i, ‖MvPolynomial.eval z (p i) * (MvPolynomial.eval z (q i) - h i z)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ => hq i z hz
      _ = (k : ℝ) * δ := by simp
      _ < ((k : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = ε := by
        rw [mul_comm]
        exact div_mul_cancel₀ ε hk.ne'
