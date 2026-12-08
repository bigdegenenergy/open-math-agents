import OMAStatements.S_mo_65944

open OMA.S_mo_65944
open Complex ComplexConjugate Metric Set MeasureTheory Filter Asymptotics ContinuousLinearMap
open scoped Convolution Topology

namespace OMA.P_mo_65944

lemma smooth_case {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hc : ∀ z r, 0 < r → (∮ w in C(z,r), f w) = 0) : Differentiable ℂ f := by
  intro z
  let L := fderiv ℝ f z
  let a : ℂ := (L 1 - I * L I) / 2
  let b : ℂ := (L 1 + I * L I) / 2
  have hL (w : ℂ) : L w = a * w + b * conj w := by
    have hw : w.re • (1 : ℂ) + w.im • I = w := by
      simpa only [real_smul, mul_one] using re_add_im w
    have hconj : conj w = (w.re : ℂ) - (w.im : ℂ) * I := by
      calc
        conj w = conj ((w.re : ℂ) + w.im * I) := congrArg conj (re_add_im w).symm
        _ = _ := by
          simp only [map_add, map_mul, conj_ofReal, conj_I, mul_neg, sub_eq_add_neg]
    calc
      L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L I := by
        conv_lhs => rw [← hw, map_add, map_smul, map_smul]
        simp only [real_smul]
      _ = a * ((w.re : ℂ) + w.im * I) + b * ((w.re : ℂ) - w.im * I) := by
        dsimp [a, b]
        ring_nf
        simp [I_sq]
      _ = _ := by rw [re_add_im, ← hconj]
  have hb : b = 0 := by
    by_contra hn
    have hp : 0 < ‖b‖ / 2 := half_pos (norm_pos_iff.mpr hn)
    obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp
      (isLittleO_iff.mp (hf z).hasFDerivAt.isLittleO hp)
    let r := δ / 2
    have hr : 0 < r := half_pos hd
    let g : ℂ → ℂ := fun w => f z + a * (w-z)
    let q : ℂ → ℂ := fun w => b * conj (w-z)
    have hg : Differentiable ℂ g := by unfold g; fun_prop
    have hq : Continuous q := by unfold q; fun_prop
    have hgi : (∮ w in C(z,r), g w) = 0 :=
      hg.differentiableOn.diffContOnCl.circleIntegral_eq_zero hr.le
    have hqi : (∮ w in C(z,r), q w) = b * ((r : ℂ)^2 * (2 * Real.pi * I)) := by
      calc
        _ = ∮ w in C(z,r), b * ((r : ℂ)^2 * (w-z)⁻¹) := by
          apply circleIntegral.integral_congr hr.le
          intro w hw
          have hw' := mem_sphere_iff_norm.mp hw
          have hne : w-z ≠ 0 := by
            intro h
            rw [h, norm_zero] at hw'
            linarith
          dsimp [q]
          congr 1
          apply (eq_mul_inv_iff_mul_eq₀ hne).2
          rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, hw']
          push_cast
          ring
        _ = _ := by rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
          circleIntegral.integral_sub_center_inv _ hr.ne']
    have he : ∀ w ∈ sphere z r, ‖f w - (g w + q w)‖ ≤ ‖b‖ / 2 * r := by
      intro w hw
      have hw' := mem_sphere_iff_norm.mp hw
      have hwδ : dist w z < δ := by rw [dist_eq_norm, hw']; dsimp [r]; linarith
      have h := hδ hwδ
      rw [hw'] at h
      convert h using 1
      congr 1
      change f w - (f z + a * (w-z) + b * conj (w-z)) = f w - f z - L (w-z)
      rw [hL]
      ring
    have hbound := circleIntegral.norm_integral_le_of_norm_le_const hr.le he
    have hfi := hf.continuous.continuousOn.circleIntegrable (c := z) (R := r) hr.le
    have hggi := hg.continuous.continuousOn.circleIntegrable (c := z) (R := r) hr.le
    have hqqi := hq.continuousOn.circleIntegrable (c := z) (R := r) hr.le
    have hsub : (∮ w in C(z,r), f w - (g w + q w)) =
        (∮ w in C(z,r), f w) - (∮ w in C(z,r), g w + q w) :=
      circleIntegral.integral_sub hfi (hggi.add hqqi)
    rw [hsub, circleIntegral.integral_add hggi hqqi,
        hc z r hr, hgi, hqi, zero_add, zero_sub, norm_neg] at hbound
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_ofNat, abs_of_pos Real.pi_pos, norm_I, mul_one] at hbound
    nlinarith [mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hr)) (norm_pos_iff.mpr hn)]
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf z, ?_⟩
  change L I = I * L 1
  have h : L 1 + I * L I = 0 := by
    dsimp [b] at hb
    exact (div_eq_zero_iff.mp hb).resolve_right (by norm_num)
  calc
    L I = -I * (I * L I) := by rw [← mul_assoc, neg_mul, I_mul_I]; ring
    _ = I * L 1 := by linear_combination -I * h

lemma convolution_circle {f : ℂ → ℂ} (hf : Continuous f)
    (hc : ∀ z r, 0 < r → (∮ w in C(z,r), f w) = 0)
    (φ : ContDiffBump (0 : ℂ)) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    (∮ w in C(z,r), ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) : ℂ → ℂ) w) = 0 := by
  let S := Icc (0 : ℝ) (2 * Real.pi)
  let K := tsupport (φ.normed volume)
  let F := fun (θ : ℝ) (t : ℂ) =>
    (φ.normed volume t) • ((circleMap 0 r θ * I) • f (circleMap z r θ - t))
  have hF : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry, F]
    have hh : Continuous (fun p : ℝ × ℂ => φ.normed volume p.2) :=
      φ.continuous_normed.comp continuous_snd
    fun_prop
  have hInt : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod φ.hasCompactSupport_normed)
  have hzero : ∀ θ t, t ∉ K → F θ t = 0 := by
    intro θ t ht
    have hz : φ.normed volume t = 0 := by
      by_contra hn
      exact ht (subset_tsupport _ hn)
    simp [F, hz]
  rw [circleIntegral_def_Icc]
  simp_rw [convolution_def, lsmul_apply, ← integral_smul, deriv_circleMap]
  change (∫ θ in S, ∫ t, (circleMap 0 r θ * I) • (φ.normed volume t • f (circleMap z r θ - t))) = 0
  calc
    _ = ∫ θ in S, ∫ t, F θ t := by
      congr 1 with θ
      congr 1 with t
      exact smul_comm _ _ _
    _ = ∫ θ in S, ∫ t in K, F θ t := by
      congr 1 with θ
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero θ)).symm
    _ = ∫ t in K, ∫ θ in S, F θ t := integral_integral_swap hInt
    _ = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      change (∫ θ in S, φ.normed volume t • ((circleMap 0 r θ * I) •
        f (circleMap z r θ - t))) = 0
      rw [integral_smul]
      have h := hc (z-t) r hr
      rw [circleIntegral_def_Icc] at h
      simp only [deriv_circleMap] at h
      have he (θ : ℝ) : circleMap z r θ - t = circleMap (z-t) r θ := by
        unfold circleMap
        ring
      have h' : (∫ θ in S, (circleMap 0 r θ * I) • f (circleMap z r θ - t)) = 0 := by
        simp_rw [he]
        exact h
      rw [h', smul_zero]

end OMA.P_mo_65944

open OMA.P_mo_65944

theorem OMA.solution : type_of% @OMA.S_mo_65944.main := by
  intro f hf hc
  let R : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨R n / 2, R n, half_pos (hR n), half_lt_self (hR n)⟩
  let g : ℕ → ℂ → ℂ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hg (n : ℕ) : Differentiable ℂ (g n) := by
    apply smooth_case
    · exact ((φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((φ n).contDiff_normed (n := 1)) hf.locallyIntegrable).differentiable_one
    · exact convolution_circle hf hc (φ n)
  have hlim : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv : TendstoLocallyUniformlyOn g f atTop univ := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2
    intro K hKU hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have huc := hK.cthickening (r := 1) |>.uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (half_pos hε)
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_min one_pos hd))] with n hn x hx
    have happrox : dist (g n x) (f x) ≤ ε / 2 := by
      apply (φ n).dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
      intro y hy
      change dist y x < R n at hy
      have hy' : dist y x < min 1 δ := lt_trans hy hn
      exact (hδ y (mem_cthickening_of_dist_le _ x _ _ hx (lt_min_iff.mp hy').1.le)
        x (self_subset_cthickening _ hx) (lt_min_iff.mp hy').2).le
    rw [dist_comm]
    exact happrox.trans_lt (half_lt_self hε)
  exact differentiableOn_univ.mp (hconv.differentiableOn
    (Eventually.of_forall fun n => (hg n).differentiableOn) isOpen_univ)
