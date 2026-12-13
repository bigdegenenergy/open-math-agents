import OMAStatements.S_mo_114075
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

open OMA.S_mo_114075
open Set MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_114075.main := by
  intro a b hab f hf
  let g : ℝ → ℝ := fun x => f (projIcc a b hab.le x)
  have hg : Continuous g := hf.restrict.comp continuous_projIcc
  refine ⟨fun x => ∫ t in a..x, g t, integral_same, ?_, ?_⟩
  · exact (continuous_primitive hg.intervalIntegrable a).continuousOn
  · intro x hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have heq : g x = f x := by
      simp [g, projIcc_of_mem hab.le hx']
    rw [← heq]
    exact integral_hasDerivAt_right (hg.intervalIntegrable a x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
