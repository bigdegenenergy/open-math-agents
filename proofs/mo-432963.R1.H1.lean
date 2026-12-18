import OMAReductions.R_mo_432963_R1
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_432963 (CircleCircle)

 theorem OMA.solution : OMA.R_mo_432963_R1.H1 := by
  intro P B C he
  obtain ⟨e, hB, hC⟩ := he
  intro a c r x y p q hcxr hcry hpx hqy hapq
  have hx := ((hB c x r).mp hcxr).dist_add_dist
  have hy := ((hB c r y).mp hcry).dist_add_dist
  have hp := (hC c p c x).mp hpx
  have hq := (hC c q c y).mp hqy
  have ha := (hC a p a q).mp hapq
  let s := Metric.sphere (e a) (dist (e a) (e p))
  have hps : e p ∈ s := by
    change dist (e p) (e a) = dist (e a) (e p)
    exact dist_comm _ _
  have hqs : e q ∈ s := by
    change dist (e q) (e a) = dist (e a) (e p)
    rw [dist_comm (e q) (e a), ← ha]
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hs : IsPreconnected s :=
    (isConnected_sphere hdim (e a) dist_nonneg).isPreconnected
  have hf : ContinuousOn (fun z => dist (e c) z) s :=
    (continuous_const.dist continuous_id).continuousOn
  have hr : dist (e c) (e r) ∈ Set.Icc (dist (e c) (e p)) (dist (e c) (e q)) := by
    refine ⟨?_, ?_⟩
    · linarith [dist_nonneg (x := e x) (y := e r)]
    · linarith [dist_nonneg (x := e r) (y := e y)]
  obtain ⟨w, hw, hwr⟩ := hs.intermediate_value hps hqs hf hr
  refine ⟨e.symm w, (hC _ _ _ _).mpr ?_, (hC _ _ _ _).mpr ?_⟩
  · change dist w (e a) = dist (e a) (e p) at hw
    rw [Equiv.apply_symm_apply, dist_comm (e a) w]
    exact hw
  · simpa only [Equiv.apply_symm_apply] using hwr
