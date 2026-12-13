import OMAStatements.S_mo_314484
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open OMA.S_mo_314484
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_314484.main := by
  intro E _ μ n k ω ω' bound c x₀ s hs hmeas hint hmeas' hbound hboundint hdiff
  constructor
  · intro v
    let eval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin n → ℝ) ℝ v).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    have heval := (eval.integral_comp_comm hint).symm
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact congrArg (fun r : ℝ => c * r) heval
  · exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x t => ω t x) (F' := fun x t => ω' t x)
      hs hmeas hint hmeas' hbound hboundint hdiff).const_smul c
