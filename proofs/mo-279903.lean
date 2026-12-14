import OMAStatements.S_mo_279903
import Mathlib.Analysis.Normed.Module.FiniteDimension

open OMA.S_mo_279903

theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ Ric hcont hpos
  have hunit (v : E) (hv : v ≠ 0) :
      (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨_, hunit u hu⟩ hcont.continuousOn
  have hxnorm : ‖x‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hxne : x ≠ 0 := by
    intro heq
    simp [heq] at hxnorm
  have hbound (v : E) : Ric x x * ‖v‖ ^ 2 ≤ Ric v v := by
    by_cases hv : v = 0
    · simp [hv]
    let w : E := (‖v‖⁻¹ : ℝ) • v
    have hw : Ric x x ≤ Ric w w := hmin (hunit v hv)
    have hrestore : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
    calc
      Ric x x * ‖v‖ ^ 2 ≤ Ric w w * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = Ric (‖v‖ • w) (‖v‖ • w) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      _ = Ric v v := by rw [hrestore]
  refine ⟨Ric x x, hpos x hxne, hbound, ?_⟩
  intro G dL_inv hnorm g v
  simpa only [hnorm g v] using hbound (dL_inv g v)
