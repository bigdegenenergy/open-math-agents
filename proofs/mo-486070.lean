import OMAStatements.S_mo_486070
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_486070

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H h
  apply (AddSubgroup.eq_top_iff' H).2
  intro x
  have hc : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have hm := H.nsmul_index_mem (x / (H.index : ℚ))
  rwa [nsmul_eq_mul, mul_div_cancel₀ x hc] at hm
