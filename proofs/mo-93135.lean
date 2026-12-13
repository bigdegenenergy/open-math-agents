import OMAStatements.S_mo_93135
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_93135

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro V _ _ _ Γ A _ _ d hd hreg _
  have hDegree := Γ.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hDegree
  have hΓ : (Fintype.card V : ℝ) * (d : ℝ) = 2 * (Γ.edgeFinset.card : ℝ) := by
    exact_mod_cast hDegree
  have hA : (∑ v : V, (A.degree v : ℝ)) = 2 * (A.edgeFinset.card : ℝ) := by
    exact_mod_cast A.sum_degrees_eq_twice_card_edges
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hEdges : (Γ.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * d / 2 := by
    linarith only [hΓ]
  simp_rw [hreg, div_eq_mul_inv]
  rw [← Finset.sum_mul, hA, hEdges]
  field_simp <;> ring
