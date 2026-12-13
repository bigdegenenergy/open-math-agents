import OMAStatements.S_mo_434052
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_434052

theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X), Matrix.trace]
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply]
