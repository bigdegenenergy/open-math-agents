import OMAStatements.S_mo_383157
import Mathlib.Tactic

open OMA.S_mo_383157

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  constructor
  · intro n m
    by_cases h : n + m = 0
    · have hm : m + n = 0 := by omega
      simp only [virasoroCocycle, if_pos h, if_pos hm]
      rw [show m = -n by omega]
      push_cast
      ring
    · have hm : m + n ≠ 0 := by omega
      simp [virasoroCocycle, h, hm]
  · intro n m k
    by_cases h : n + m + k = 0
    · have hm : m + k + n = 0 := by omega
      have hk : k + n + m = 0 := by omega
      simp only [virasoroCocycle, if_pos h, if_pos hm, if_pos hk]
      rw [show k = -(n + m) by omega]
      push_cast
      ring
    · have hm : m + k + n ≠ 0 := by omega
      have hk : k + n + m ≠ 0 := by omega
      simp [virasoroCocycle, h, hm, hk]
