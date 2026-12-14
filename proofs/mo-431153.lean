import OMAStatements.S_mo_431153
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_431153

theorem OMA.solution : type_of% @OMA.S_mo_431153.main := by
  intro T t σ hle f g f' g' hf hg
  by_cases h : t < σ
  · simp only [HasDeltaDerivAt, if_pos h] at hf hg ⊢
    rw [hf, hg]
    have hden : σ - t ≠ 0 := ne_of_gt (sub_pos.mpr h)
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hden] <;> ring
  · simp only [HasDeltaDerivAt, if_neg h] at hf hg ⊢
    have heq : t = σ := le_antisymm hle (le_of_not_gt h)
    subst σ
    refine ⟨?_, ?_, ?_⟩
    · with_unfolding_all exact HasDerivWithinAt.add hf hg
    · with_unfolding_all exact HasDerivWithinAt.mul hf hg
    · rw [add_comm (f t * g')]
      with_unfolding_all exact HasDerivWithinAt.mul hf hg
