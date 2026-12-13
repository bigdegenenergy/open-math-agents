import OMAStatements.S_mo_195122
import Mathlib.Tactic

open OMA.S_mo_195122

theorem OMA.solution : type_of% @OMA.S_mo_195122.main := by
  constructor
  · intro a c u u' u'' hu hu'
    let p : ℝ := 1 - c
    refine ⟨fun z => p * z ^ (p - 1) * u z + z ^ p * u' z,
      fun z => (p * ((p - 1) * z ^ (p - 1 - 1)) * u z + p * z ^ (p - 1) * u' z) +
        (p * z ^ (p - 1) * u' z + z ^ p * u'' z), ?_, ?_, ?_⟩
    · intro z hz
      have h := Real.hasDerivAt_rpow_const (x := z) (p := p) (Or.inl hz.ne')
      exact h.mul (hu z hz)
    · intro z hz
      have h := Real.hasDerivAt_rpow_const (x := z) (p := p) (Or.inl hz.ne')
      have h' := Real.hasDerivAt_rpow_const (x := z) (p := p - 1) (Or.inl hz.ne')
      exact ((h'.const_mul p).mul (hu z hz)).add (h.mul (hu' z hz))
    · intro z hz
      change z * ((p * ((p - 1) * z ^ (p - 1 - 1)) * u z + p * z ^ (p - 1) * u' z) +
        (p * z ^ (p - 1) * u' z + z ^ p * u'' z)) +
        (c - z) * (p * z ^ (p - 1) * u z + z ^ p * u' z) - a * (z ^ p * u z) =
        z ^ p * (z * u'' z + ((2 - c) - z) * u' z - (1 + a - c) * u z)
      have shift (b : ℝ) : z * z ^ (b - 1) = z ^ b := by
        calc
          z * z ^ (b - 1) = z ^ (1 : ℝ) * z ^ (b - 1) := by rw [Real.rpow_one]
          _ = z ^ (1 + (b - 1)) := (Real.rpow_add hz _ _).symm
          _ = z ^ b := by rw [show 1 + (b - 1) = b by ring]
      have h₁ := shift p
      have h₂ := shift (p - 1)
      have hw :
          z * ((p * ((p - 1) * z ^ (p - 1 - 1)) * u z + p * z ^ (p - 1) * u' z) +
            (p * z ^ (p - 1) * u' z + z ^ p * u'' z)) =
            p * (p - 1) * z ^ (p - 1) * u z + 2 * p * z ^ p * u' z + z * z ^ p * u'' z := by
        linear_combination (2 * p * u' z) * h₁ + (p * (p - 1) * u z) * h₂
      rw [hw]
      dsimp only [p] at h₁ ⊢
      linear_combination (-(1 - c) * u z) * h₁
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
