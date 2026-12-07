import OMAStatements.S_mo_282557

open OMA.S_mo_282557

theorem OMA.solution : type_of% @OMA.S_mo_282557.main := by
  have hc : Continuous (fun r : ℝ => (r : X)) := AddCircle.continuous_mk' (1 : ℝ)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u t ht x
    have h : sol (-1) 0 u 0 t x = Real.exp (-t) * u (x - (t : X)) := by simp [sol]
    rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hu : |u (x - (t : X))| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using u.norm_coe_le_norm (x - (t : X))
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  · intro T hT h
    obtain ⟨f, hf⟩ := h (ContinuousMap.const X 1) 1 one_pos
    have h1 := hf 0
    have h0 : sol (-1) 0 0 f T 0 = 0 := by simp [sol]
    rw [h0] at h1
    simp at h1
  · intro T hT h
    obtain ⟨f, hf⟩ := h (ContinuousMap.const X 1)
    have h1 := hf 0
    simp [sol] at h1
  · intro T hT u v
    let F : Input := ⟨fun p => (v (p.2 + ((T - p.1 : ℝ) : X)) - u (p.2 - (p.1 : X))) / T,
      ((v.continuous.comp (continuous_snd.add (hc.comp (continuous_const.sub continuous_fst)))).sub
        (u.continuous.comp (continuous_snd.sub (hc.comp continuous_fst)))).div_const T⟩
    refine ⟨F, fun x => ?_⟩
    have key : ∀ s : ℝ, Real.exp (0 * (T - s)) * 1 * F (s, x - ((T - s : ℝ) : X))
        = (v x - u (x - (T : X))) / T := by
      intro s
      have e1 : x - ((T - s : ℝ) : X) + ((T - s : ℝ) : X) = x := sub_add_cancel _ _
      have e2 : x - ((T - s : ℝ) : X) - (s : X) = x - (T : X) := by
        rw [AddCircle.coe_sub]; abel
      show Real.exp (0 * (T - s)) * 1 *
        ((v (x - ((T - s : ℝ) : X) + ((T - s : ℝ) : X)) - u (x - ((T - s : ℝ) : X) - (s : X))) / T) = _
      rw [e1, e2]; simp
    rw [sol, intervalIntegral.integral_congr (fun s _ => key s)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, zero_mul, Real.exp_zero, one_mul,
      sub_zero]
    field_simp
    ring
  · intro h
    have h1 := h (ContinuousMap.const X 1)
    have e : (fun t => sol 0 1 (ContinuousMap.const X 1) 0 t 0) = fun _ => (1 : ℝ) := by
      funext t; simp [sol]
    rw [e] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
