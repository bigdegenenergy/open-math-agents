import OMAStatements.S_mo_479388
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_479388
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  constructor
  · intro Ωs αs βs Ω α β dα dβ hα _ hdα hdβ
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine Tendsto.congr (fun s => ?_) ((hdα.const_mul c).add hdβ)
      simp only [div_eq_mul_inv]
      ring
    · refine Tendsto.congr (fun s => ?_) ((hα.mul hdβ).add (hdα.mul_const β))
      simp only [div_eq_mul_inv]
      ring
    · intro c
      simpa only [sub_self, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro αs h
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    simpa only [Real.dist_eq] using h
