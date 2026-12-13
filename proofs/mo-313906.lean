import OMAStatements.S_mo_313906
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open OMA.S_mo_313906

theorem OMA.solution : type_of% @OMA.S_mo_313906.main := by
  intro A _ _ _ _ x y
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    simp only [IsSelfAdjoint, jmul, star_smul, star_trivial, star_add, star_mul,
      hx.star_eq, hy.star_eq]
    rw [add_comm (y * x) (x * y)]
  · unfold jmul
    rw [add_comm (x * y) (y * x)]
  · have square : jmul x x = x * x := by
      unfold jmul
      rw [smul_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        one_smul]
    rw [square]
    simp only [jmul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
    apply congrArg ((1 / 2 : ℝ) • ·)
    apply congrArg ((1 / 2 : ℝ) • ·)
    noncomm_ring
