import OMAStatements.S_mo_339031
import Mathlib.Tactic.Group

open OMA.S_mo_339031

theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G _
  have hcomp (x y : G) : conjOp x⁻¹ (conjOp x y) = y := by
    simp [conjOp, mul_assoc]
  have hcomp' (x y : G) : conjOp x (conjOp x⁻¹ y) = y := by
    simpa only [inv_inv] using hcomp x⁻¹ y
  have hdist (x y z : G) :
      conjOp x (conjOp y z) = conjOp (conjOp x y) (conjOp x z) := by
    simp only [conjOp, mul_inv_rev, inv_inv]
    group
  refine ⟨?_, ?_, hdist, ?_, ?_⟩
  · intro x
    simp [conjOp, mul_assoc]
  · intro x
    exact Function.bijective_iff_has_inverse.mpr ⟨conjOp x⁻¹, hcomp x, hcomp' x⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p => (p.2, conjOp p.2⁻¹ p.1), ?_, ?_⟩
    · rintro ⟨x, y⟩
      change (x, conjOp x⁻¹ (conjOp x y)) = (x, y)
      rw [hcomp]
    · rintro ⟨x, y⟩
      change (conjOp y (conjOp y⁻¹ x), y) = (x, y)
      rw [hcomp']
  · rintro ⟨x, y, z⟩
    change (conjOp (conjOp x y) (conjOp x z), conjOp x y, x) =
      (conjOp x (conjOp y z), conjOp x y, x)
    exact congrArg (fun a => (a, conjOp x y, x)) (hdist x y z).symm
