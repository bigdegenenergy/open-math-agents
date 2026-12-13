import OMAStatements.S_mo_404184
import Mathlib.Tactic.Abel

open OMA.S_mo_404184

theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  have derivation (d : A →ₗ[k] A) :
      (∀ a b, gerstenhaber10 m d a b = 0) ↔
      (∀ a b, d (m a b) = m (d a) b + m a (d b)) := by
    constructor
    · intro h a b
      exact (sub_eq_zero.mp (h a b)).symm
    · intro h a b
      exact sub_eq_zero.mpr (h a b).symm
  refine ⟨derivation, ?_, ?_⟩
  · intro d₁ d₂ h₁ h₂
    have hd₁ := (derivation d₁).mp h₁
    have hd₂ := (derivation d₂).mp h₂
    apply (derivation (commBracket d₁ d₂)).mpr
    intro a b
    simp only [commBracket, LinearMap.sub_apply, LinearMap.comp_apply,
      hd₁, hd₂, map_add, map_sub]
    abel
  · intro d₁ d₂ d₃
    ext a
    simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, map_sub]
    abel
