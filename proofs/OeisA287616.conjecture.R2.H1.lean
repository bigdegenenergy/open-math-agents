import OMAReductions.R_OeisA287616_conjecture_R2
import Mathlib

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R2.H1 := by
  intro k z
  cases k with
  | zero =>
    exact ⟨0, 0, z, by simp⟩
  | succ m =>
    refine ⟨m, m + 1, z, ?_⟩
    have hT : (m * (m + 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      by_cases h : m % 2 = 0
      · simp [h]
      · have h' : (m + 1) % 2 = 0 := by omega
        simp [h']
    have hP : ((m + 1) * (3 * (m + 1) + 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      by_cases h : (m + 1) % 2 = 0
      · simp [h]
      · have h' : (3 * (m + 1) + 1) % 2 = 0 := by omega
        simp [h']
    have hsum : m * (m + 1) + (m + 1) * (3 * (m + 1) + 1) =
        4 * (m + 1) ^ 2 := by ring
    change 2 * (m + 1) ^ 2 + z * (5 * z + 1) / 2 =
      m * (m + 1) / 2 + (m + 1) * (3 * (m + 1) + 1) / 2 + z * (5 * z + 1) / 2
    omega
