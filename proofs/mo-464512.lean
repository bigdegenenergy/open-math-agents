import OMAStatements.S_mo_464512
import Mathlib.Tactic.Abel

open OMA.S_mo_464512

theorem OMA.solution : type_of% @OMA.S_mo_464512.main := by
  intro k A _ _ _ D₁ D₂ D₃ h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [OMA.S_mo_464512.comm, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [h₂ a b, h₁ a b]
    simp only [map_add, h₁ (D₂ a) b, h₁ a (D₂ b),
      h₂ (D₁ a) b, h₂ a (D₁ b), sub_mul, mul_sub]
    abel
  · simp only [OMA.S_mo_464512.comm, sub_self]
  · ext a
    simp only [OMA.S_mo_464512.comm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_sub]
    abel
