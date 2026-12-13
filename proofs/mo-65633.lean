import OMAStatements.S_mo_65633
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_65633

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  intro A _ _ E hOne hSquare
  constructor
  · intro X Y
    have hQuadratic (t : ℝ) :
        0 ≤ E (X * X) * (t * t) + (2 * E (X * Y)) * t + E (Y * Y) := by
      have hExpand :
          E ((t • X + Y) * (t • X + Y)) =
            E (X * X) * (t * t) + (2 * E (X * Y)) * t + E (Y * Y) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          map_add, map_smul, smul_eq_mul, mul_comm Y X]
        ring
      rw [← hExpand]
      exact hSquare (t • X + Y)
    have hDiscrim := discrim_le_zero hQuadratic
    rw [discrim] at hDiscrim
    nlinarith only [hDiscrim]
  · intro X
    have hVariance :
        E ((X - E X • (1 : A)) * (X - E X • (1 : A))) =
          E (X * X) - (E X) ^ 2 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        map_sub, map_smul, smul_eq_mul, hOne]
      ring
    exact ⟨hVariance, hVariance ▸ hSquare (X - E X • (1 : A))⟩
