import OMAStatements.S_mo_53353

open OMA.S_mo_53353
open Filter MeasureTheory Set
open scoped Topology

namespace OMA.P_mo_53353

lemma laplaceCos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * Real.cos (u * x)) =
      t / (t ^ 2 + u ^ 2) := by
  let a : ℂ := -(t : ℂ) + (u : ℂ) * Complex.I
  have ha : a.re < 0 := by simpa [a] using neg_lt_zero.mpr ht
  have hr (x : ℝ) :
      (Complex.exp (a * (x : ℂ))).re =
        Real.exp (-t * x) * Real.cos (u * x) := by
    simp [a, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  simp_rw [← hr, ← RCLike.re_to_complex]
  rw [integral_re (integrableOn_exp_mul_complex_Ioi ha 0),
    RCLike.re_to_complex, integral_exp_mul_complex_Ioi ha 0]
  simp [a, Complex.div_re, Complex.normSq_apply, pow_two]

lemma eval {t : ℝ} (ht : 0 < t) : damped t = Real.pi / 2 - Real.arctan t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let f (x u : ℝ) := Real.exp (-t * x) * Real.cos (u * x)
  have hG : Integrable (fun p : ℝ × ℝ => Real.exp (-t * p.1) * (1 : ℝ)) (μ.prod ν) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).mul_prod
      (integrable_const (μ := ν) (1 : ℝ))
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine hG.mono (by dsimp [Function.uncurry, f]; fun_prop) ?_
    exact Eventually.of_forall fun p => by
      simp only [Function.uncurry, f, norm_mul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_one, mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hx (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      (∫ u, f x u ∂ν) = Real.sin x / x * Real.exp (-t * x) := by
    have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
    change (∫ u in Ioc (0 : ℝ) 1, Real.exp (-t * x) * Real.cos (u * x)) = _
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_right Real.cos hx0]
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  calc
    damped t = ∫ x, ∫ u, f x u ∂ν ∂μ := by
      unfold damped
      exact setIntegral_congr_fun measurableSet_Ioi fun x h => (hx x h).symm
    _ = ∫ u, ∫ x, f x u ∂μ ∂ν := integral_integral_swap hf
    _ = ∫ u in Ioc (0 : ℝ) 1, t / (t ^ 2 + u ^ 2) := by
      simp_rw [f, μ, ν, laplaceCos ht]
    _ = Real.pi / 2 - Real.arctan t := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_div_sq_add_sq]
      simpa [one_div] using Real.arctan_inv_of_pos ht

end OMA.P_mo_53353

theorem OMA.solution : type_of% @OMA.S_mo_53353.main := by
  refine ⟨fun _ ht => OMA.P_mo_53353.eval ht, ?_⟩
  have h : Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have hc : Continuous (fun t : ℝ => Real.pi / 2 - Real.arctan t) :=
      continuous_const.sub Real.continuous_arctan
    simpa using (hc.continuousWithinAt : ContinuousWithinAt
      (fun t : ℝ => Real.pi / 2 - Real.arctan t) (Ioi 0) 0).tendsto
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  exact (OMA.P_mo_53353.eval ht).symm
