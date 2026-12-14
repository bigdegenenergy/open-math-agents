import OMAStatements.S_mo_501362
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring

open OMA.S_mo_501362

theorem OMA.solution : type_of% @OMA.S_mo_501362.main := by
  intro lam hlam
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    funext k
    rw [← mul_assoc, Real.mul_self_sqrt (hlam k)]
  · intro u v
    congr 1
    funext k
    ring
  · intro u
    apply tsum_nonneg
    intro k
    rw [mul_assoc]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · intro u
    congr 1
    funext k
    rw [mul_pow, Real.sq_sqrt (hlam k)]
    ring
  · intro μ hμ h k
    have hk : μ k * μ k = lam k := by
      simpa using congrFun (h (fun _ => 1)) k
    calc
      μ k = Real.sqrt (μ k ^ 2) := (Real.sqrt_sq (hμ k)).symm
      _ = Real.sqrt (lam k) := by rw [pow_two, hk]
