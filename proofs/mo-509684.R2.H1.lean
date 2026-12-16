import OMAReductions.R_mo_509684_R2
import Mathlib

-- Credit: @bigdegenenergy for the prime-power certificate reduction.
theorem OMA.solution : OMA.R_mo_509684_R2.H1 := by
  intro j hj hj'
  interval_cases j
  · refine ⟨{3, 9, 19}, by decide, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by decide, by decide, by decide, 3, 1, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 2, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 19, 1, by decide, by decide, by decide⟩
  · refine ⟨{2, 4}, by decide, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨by decide, by decide, by decide, 2, 1, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 2, 2, by decide, by decide, by decide⟩
  · refine ⟨{7}, by decide, ?_⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst q
    exact ⟨by decide, by decide, by decide, 7, 1, by decide, by decide, by decide⟩
