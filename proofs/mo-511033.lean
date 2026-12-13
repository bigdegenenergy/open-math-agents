import OMAStatements.S_mo_511033
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.LinearAlgebra.BilinearMap

open OMA.S_mo_511033
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_511033.main := by
  intro E F _ _ _ _ _ _ _ _ b P Q hP hQ hb
  refine continuous_iff_continuousAt.2 fun p => ?_
  change Tendsto (fun q : E × F => b q.1 q.2) (𝓝 p) (𝓝 (b p.1 p.2))
  have hbound : Continuous (fun q : E × F =>
      P (q.1 - p.1) * Q q.2 + P p.1 * Q (q.2 - p.2)) :=
    ((hP.comp (continuous_fst.sub continuous_const)).mul (hQ.comp continuous_snd)).add
      (continuous_const.mul (hQ.comp (continuous_snd.sub continuous_const)))
  have hlim : Tendsto (fun q : E × F =>
      P (q.1 - p.1) * Q q.2 + P p.1 * Q (q.2 - p.2)) (𝓝 p) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self, map_zero, zero_mul, mul_zero, add_zero] using
      hbound.continuousAt (x := p)
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) ?_ hlim)
  intro q
  have heq : b q.1 q.2 - b p.1 p.2 =
      b (q.1 - p.1) q.2 + b p.1 (q.2 - p.2) := by
    rw [LinearMap.map_sub₂, map_sub, sub_add_sub_cancel]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))
