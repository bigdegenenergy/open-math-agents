import OMAReductions.R_mse_4632595_R2
import Mathlib

-- Credit: @bigdegenenergy.

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mse_4632595_R2.H1 := by
  unfold OMA.R_mse_4632595_R2.H1
  intro m hlo hhi h₂ h₃
  have hm : m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19 ∨
      m = 23 ∨ m = 25 ∨ m = 29 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨12, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
