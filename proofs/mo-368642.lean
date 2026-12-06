import OMAStatements.S_mo_368642

open OMA.S_mo_368642
open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_368642.main := by
  let f : ℂ → ℝ := fun z => 1 + Real.sqrt (‖z‖ - 1)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact continuous_const.add (Real.continuous_sqrt.comp (continuous_norm.sub continuous_const))
  · intro z hz
    have hn : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    simp [f, hn]
  have hi (t : ℝ) (ht : 0 ≤ t) :
      diskBoundaryIntegral f t = (2 * Real.pi) * ((1 + Real.sqrt t) * (1 + t)) := by
    have hp : 0 ≤ 1 + t := by linarith
    simp [diskBoundaryIntegral, f, deriv_circleMap, norm_mul, norm_circleMap_zero,
      abs_of_nonneg hp, intervalIntegral.integral_const, smul_eq_mul] <;> ring
  have hzero : diskBoundaryIntegral f 0 = 2 * Real.pi := by
    rw [hi 0 le_rfl]
    simp
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · exact hpos.mono fun t ht => Real.sqrt_pos.2 ht
  have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hs
  have hp : 0 < 2 * Real.pi := by positivity
  have hlim := hinv.const_mul_atTop hp
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [hpos] with t ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rw [hi t ht.le, hzero]
  apply (le_div_iff₀ ht).2
  have hm : (Real.sqrt t)⁻¹ * t = Real.sqrt t := calc
    _ = (Real.sqrt t)⁻¹ * (Real.sqrt t)^2 :=
      congrArg (fun x : ℝ => (Real.sqrt t)⁻¹ * x) (Real.sq_sqrt ht.le).symm
    _ = _ := by field_simp
  calc
    2 * Real.pi * (Real.sqrt t)⁻¹ * t = 2 * Real.pi * Real.sqrt t := by
      rw [mul_assoc, hm]
    _ ≤ _ := by
      have h : 0 ≤ 2 * Real.pi * ((1 + Real.sqrt t) * t) := by positivity
      linarith [show (2 * Real.pi) * ((1 + Real.sqrt t) * (1 + t)) - 2 * Real.pi =
        2 * Real.pi * Real.sqrt t + 2 * Real.pi * ((1 + Real.sqrt t) * t) by ring]
