import OMAStatements.S_mo_275942

open OMA.S_mo_275942

namespace OMA.P_mo_275942

open Filter MeasureTheory Set FourierTransform
open scoped Topology Real ComplexConjugate SchwartzMap ContDiff

lemma ac_congr {f g : ℝ → ℂ} {u v : ℝ} (hg : AbsolutelyContinuousOnInterval g u v)
    (hfg : Set.EqOn f g (uIcc u v)) :
    AbsolutelyContinuousOnInterval f u v := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hsum : ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) =
      ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hfg (hE.1 i hi).1, hfg (hE.1 i hi).2]
  rw [hsum]
  exact h E hE hlen

lemma ac_re {G : ℝ → ℂ} {u v : ℝ} (hG : AbsolutelyContinuousOnInterval G u v) :
    AbsolutelyContinuousOnInterval (fun t => (G t).re) u v := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hG ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (h E hE hlen)⟩
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

lemma ac_im {G : ℝ → ℂ} {u v : ℝ} (hG : AbsolutelyContinuousOnInterval G u v) :
    AbsolutelyContinuousOnInterval (fun t => (G t).im) u v := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hG ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (h E hE hlen)⟩
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

lemma ac_ofReal {g : ℝ → ℝ} {u v : ℝ} (hg : AbsolutelyContinuousOnInterval g u v) :
    AbsolutelyContinuousOnInterval (fun t => (g t : ℂ)) u v := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (h E hE hlen)⟩
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]

lemma ac_complex_ae_hasDerivAt {G : ℝ → ℂ} {u v : ℝ} (hG : AbsolutelyContinuousOnInterval G u v) :
    ∀ᵐ t, t ∈ uIcc u v →
      HasDerivAt G
        (Complex.ofReal (deriv (fun x => (G x).re) t) + Complex.ofReal (deriv (fun x => (G x).im) t) * Complex.I) t := by
  filter_upwards [(ac_re hG).ae_differentiableAt, (ac_im hG).ae_differentiableAt] with t hre him ht
  have h1 : HasDerivAt (fun x => Complex.ofReal (G x).re) (Complex.ofReal (deriv (fun x => (G x).re) t)) t :=
    (hre ht).hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun x => Complex.ofReal (G x).im * Complex.I)
      (Complex.ofReal (deriv (fun x => (G x).im) t) * Complex.I) t :=
    (him ht).hasDerivAt.ofReal_comp.mul_const Complex.I
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (Complex.re_add_im (G x)).symm)

lemma ac_complex_ae_differentiableAt {G : ℝ → ℂ} {u v : ℝ}
    (hG : AbsolutelyContinuousOnInterval G u v) :
    ∀ᵐ t, t ∈ uIcc u v → DifferentiableAt ℝ G t := by
  filter_upwards [ac_complex_ae_hasDerivAt hG] with t ht hmem
  exact (ht hmem).differentiableAt

lemma ac_complex_intervalIntegrable_deriv {G : ℝ → ℂ} {u v : ℝ}
    (hG : AbsolutelyContinuousOnInterval G u v) :
    IntervalIntegrable (deriv G) volume u v := by
  have hre : IntervalIntegrable (fun t => Complex.ofReal (deriv (fun x => (G x).re) t)) volume u v :=
    ⟨Complex.ofRealCLM.integrable_comp (ac_re hG).intervalIntegrable_deriv.1,
     Complex.ofRealCLM.integrable_comp (ac_re hG).intervalIntegrable_deriv.2⟩
  have him0 : IntervalIntegrable (fun t => Complex.ofReal (deriv (fun x => (G x).im) t)) volume u v :=
    ⟨Complex.ofRealCLM.integrable_comp (ac_im hG).intervalIntegrable_deriv.1,
     Complex.ofRealCLM.integrable_comp (ac_im hG).intervalIntegrable_deriv.2⟩
  have him : IntervalIntegrable (fun t => Complex.ofReal (deriv (fun x => (G x).im) t) * Complex.I) volume u v :=
    him0.mul_const Complex.I
  refine (hre.add him).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ac_complex_ae_hasDerivAt hG] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).deriv.symm

lemma ac_complex_integral_deriv_eq_sub {G : ℝ → ℂ} {u v : ℝ}
    (hG : AbsolutelyContinuousOnInterval G u v) :
    ∫ t in u..v, deriv G t = G v - G u := by
  have hcongr : ∫ t in u..v, deriv G t =
      ∫ t in u..v, (Complex.ofReal (deriv (fun x => (G x).re) t) +
        Complex.ofReal (deriv (fun x => (G x).im) t) * Complex.I) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ac_complex_ae_hasDerivAt hG] with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem)).deriv
  have hre : IntervalIntegrable (fun t => Complex.ofReal (deriv (fun x => (G x).re) t)) volume u v :=
    ⟨Complex.ofRealCLM.integrable_comp (ac_re hG).intervalIntegrable_deriv.1,
     Complex.ofRealCLM.integrable_comp (ac_re hG).intervalIntegrable_deriv.2⟩
  have him0 : IntervalIntegrable (fun t => Complex.ofReal (deriv (fun x => (G x).im) t)) volume u v :=
    ⟨Complex.ofRealCLM.integrable_comp (ac_im hG).intervalIntegrable_deriv.1,
     Complex.ofRealCLM.integrable_comp (ac_im hG).intervalIntegrable_deriv.2⟩
  have him : IntervalIntegrable (fun t => Complex.ofReal (deriv (fun x => (G x).im) t) * Complex.I) volume u v :=
    him0.mul_const Complex.I
  rw [hcongr, intervalIntegral.integral_add hre him,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    (ac_re hG).integral_deriv_eq_sub, (ac_im hG).integral_deriv_eq_sub]
  apply Complex.ext <;> simp

lemma ac_complex_integral_exp_mul_deriv {G : ℝ → ℂ} {w : ℂ} {u v : ℝ}
    (hG : AbsolutelyContinuousOnInterval G u v) :
    ∫ t in u..v, Complex.exp (-w * (t : ℂ)) * deriv G t =
      Complex.exp (-w * (v : ℂ)) * G v - Complex.exp (-w * (u : ℂ)) * G u +
        w * ∫ t in u..v, Complex.exp (-w * (t : ℂ)) * G t := by
  have hexp_cd : ContDiff ℝ 1 (fun t : ℝ => Complex.exp (-w * (t : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t : ℝ => Complex.exp (-w * (t : ℂ))) u v :=
    hexp_cd.contDiffOn.absolutelyContinuousOnInterval
  have hprod_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ => Complex.exp (-w * (t : ℂ)) * G t) u v :=
    hexp_ac.smul hG
  have hderiv_eq : ∫ t in u..v, deriv (fun x : ℝ => Complex.exp (-w * (x : ℂ)) * G x) t =
      ∫ t in u..v, ((-w) * (Complex.exp (-w * (t : ℂ)) * G t) +
        Complex.exp (-w * (t : ℂ)) * deriv G t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ac_complex_ae_differentiableAt hG] with t ht hmem
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-w * (x : ℂ)))
        (Complex.exp (-w * (t : ℂ)) * (-w)) t := by
      have hlin : HasDerivAt (fun x : ℝ => -w * (x : ℂ)) (-w) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-w)
      exact hlin.cexp
    have h2 : HasDerivAt G (deriv G t) t := (ht (uIoc_subset_uIcc hmem)).hasDerivAt
    have hmul : HasDerivAt (fun x : ℝ => Complex.exp (-w * (x : ℂ)) * G x)
        (Complex.exp (-w * (t : ℂ)) * (-w) * G t + Complex.exp (-w * (t : ℂ)) * deriv G t) t :=
      h1.mul h2
    rw [hmul.deriv]
    ring
  have hsub := ac_complex_integral_deriv_eq_sub hprod_ac
  rw [hderiv_eq] at hsub
  have hint1 : IntervalIntegrable (fun t : ℝ => (-w) * (Complex.exp (-w * (t : ℂ)) * G t))
      volume u v := by
    have hcont : ContinuousOn (fun t : ℝ => (-w) * (Complex.exp (-w * (t : ℂ)) * G t)) (uIcc u v) :=
      continuousOn_const.mul ((hexp_cd.continuous.continuousOn).mul hG.continuousOn)
    exact hcont.intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => Complex.exp (-w * (t : ℂ)) * deriv G t)
      volume u v :=
    (ac_complex_intervalIntegrable_deriv hG).continuousOn_mul hexp_cd.continuous.continuousOn
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hsub
  linear_combination hsub

lemma intervalIntegrable_complex_ac_integral {k : ℝ → ℂ} {c u v : ℝ}
    (hk : IntervalIntegrable k volume u v) (hc : c ∈ uIcc u v) :
    AbsolutelyContinuousOnInterval (fun t => ∫ x in c..t, k x) u v := by
  have hkre : IntervalIntegrable (fun x => (k x).re) volume u v :=
    ⟨Complex.reCLM.integrable_comp hk.1, Complex.reCLM.integrable_comp hk.2⟩
  have hkim : IntervalIntegrable (fun x => (k x).im) volume u v :=
    ⟨Complex.imCLM.integrable_comp hk.1, Complex.imCLM.integrable_comp hk.2⟩
  have hre : AbsolutelyContinuousOnInterval (fun t => Complex.ofReal (∫ x in c..t, (k x).re)) u v :=
    ac_ofReal (hkre.absolutelyContinuousOnInterval_intervalIntegral hc)
  have him : AbsolutelyContinuousOnInterval
      (fun t => Complex.I • Complex.ofReal (∫ x in c..t, (k x).im)) u v :=
    (ac_ofReal (hkim.absolutelyContinuousOnInterval_intervalIntegral hc)).const_smul Complex.I
  refine ac_congr (hre.add him) fun t ht => ?_
  have hkt : IntervalIntegrable k volume c t := hk.mono_set (uIcc_subset_uIcc hc ht)
  have h1 : (∫ x in c..t, k x).re = ∫ x in c..t, (k x).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hkt).symm
  have h2 : (∫ x in c..t, k x).im = ∫ x in c..t, (k x).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hkt).symm
  simp only [Pi.add_apply, smul_eq_mul]
  rw [← h1, ← h2, mul_comm Complex.I, Complex.re_add_im]

lemma tendsto_intervalIntegral_Ioc_zero_one {h : ℝ → ℂ} (hh : IntegrableOn h (Ioc 0 1) volume) :
    Tendsto (fun u => ∫ t in u..(1 : ℝ), h t) (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, h t)) := by
  have hint : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hh
  have hcont : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, h t) (Icc 0 1) := by
    have hh_icc : IntegrableOn h (uIcc 0 1) volume := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), integrableOn_Icc_iff_integrableOn_Ioc]
      exact hh
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := (1 : ℝ)) hh_icc
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using this
  have h0 : Tendsto (fun u => ∫ t in (0 : ℝ)..u, h t) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hmem : Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
      have : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
      exact Filter.mem_of_superset this Ioo_subset_Icc_self
    have h1 := (hcont 0 (by simp)).tendsto
    rw [intervalIntegral.integral_same] at h1
    exact h1.mono_left (nhdsWithin_le_iff.2 hmem)
  have hsub : Tendsto (fun u => (∫ t in (0 : ℝ)..1, h t) - ∫ t in (0 : ℝ)..u, h t)
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((∫ t in (0 : ℝ)..1, h t) - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hsub
  refine hsub.congr' ?_
  have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hmem] with u hu
  have h1 : IntervalIntegrable h volume 0 u :=
    hint.mono_set (uIcc_subset_uIcc (by simp) (by simp [hu.1.le, hu.2.le]))
  have h2 : IntervalIntegrable h volume u 1 :=
    hint.mono_set (uIcc_subset_uIcc (by simp [hu.1.le, hu.2.le]) (by simp))
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  abel

lemma lp_fourier_ae_eq_fourier {g : ℝ → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ) (hg2.toLp g)) =ᵐ[volume] 𝓕 g := by
  have hv_loc : LocallyIntegrable (⇑((Lp.fourierTransformₗᵢ ℝ ℂ) (hg2.toLp g))) volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  have hfg_cont : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hg1
  have hfg_loc : LocallyIntegrable (𝓕 g) volume := hfg_cont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hv_loc hfg_loc fun φ hφ_smooth hφ_cpt => ?_
  have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
  have hψ_smooth : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ : 𝓢(ℝ, ℂ) := hψ_cpt.toSchwartzMap hψ_smooth
  have hψ_coe : ∀ x, ψ x = (φ x : ℂ) := fun _ => rfl
  have hL : ∫ x, φ x • ⇑((Lp.fourierTransformₗᵢ ℝ ℂ) (hg2.toLp g)) x =
      (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℝ ℂ) (hg2.toLp g))) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [hψ_coe, Complex.real_smul]
  have hTD : (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℝ ℂ) (hg2.toLp g))) ψ =
      (Lp.toTemperedDistribution (hg2.toLp g)) (𝓕 ψ) := by
    have h := Lp.fourier_toTemperedDistribution_eq (hg2.toLp g)
    change (Lp.toTemperedDistribution (𝓕 (hg2.toLp g))) ψ = _
    rw [← h]
    rfl
  have hR1 : (Lp.toTemperedDistribution (hg2.toLp g)) (𝓕 ψ) = ∫ t, (𝓕 ψ) t • g t := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp] with t ht
    rw [ht]
  have hR2 : ∫ t, (𝓕 ψ) t • g t = ∫ x, ψ x • (𝓕 g) x := by
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext x y; simp [real_inner_comm]
    have hvf := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hg1 (ψ.integrable (μ := volume))
    rw [hflip] at hvf
    have hvf' : ∫ t, g t • (𝓕 ψ) t = ∫ x, (𝓕 g) x • ψ x := by
      simp_rw [SchwartzMap.fourier_coe]
      exact hvf.symm
    simpa only [smul_eq_mul, mul_comm] using hvf'
  rw [hL, hTD, hR1, hR2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [hψ_coe, Complex.real_smul]

lemma bounded_on_Ioc_zero_one {h : ℝ → ℂ} (hcont : ContinuousOn h (Ioi 0))
    (h0 : Tendsto h (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ‖h t‖ ≤ M := by
  have hnorm : Tendsto (fun t => ‖h t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using h0.norm
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hnorm 1 zero_lt_one
  let d := min (δ / 2) 1
  have hdpos : 0 < d := lt_min (half_pos hδpos) zero_lt_one
  have hdle : d ≤ 1 := min_le_right _ _
  have hcomp : IsCompact (Icc d 1) := isCompact_Icc
  have hcont_cc : ContinuousOn (fun t => ‖h t‖) (Icc d 1) :=
    (hcont.mono fun t ht => lt_of_lt_of_le hdpos ht.1).norm
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont_cc
  refine ⟨max 1 (max 0 M₁), le_trans zero_le_one (le_max_left _ _), fun t ht => ?_⟩
  by_cases htd : t < d
  · have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le htd (le_trans (min_le_left _ _) (half_lt_self hδpos).le)
    have hlt := hδ ht.1 hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact le_trans hlt.le (le_max_left _ _)
  · push_neg at htd
    have hle := hM₁ t ⟨htd, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
    exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))

lemma bounded_on_Ici_one {h : ℝ → ℂ} (hcont : ContinuousOn h (Ici 1))
    {L : ℂ} (hinf : Tendsto h atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (1 : ℝ), ‖h t‖ ≤ M := by
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 hinf 1 zero_lt_one)
  let B := max R 1
  have hcomp : IsCompact (Icc 1 B) := isCompact_Icc
  have hcont_cc : ContinuousOn (fun t => ‖h t‖) (Icc 1 B) :=
    (hcont.mono fun t ht => ht.1).norm
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont_cc
  refine ⟨max (‖L‖ + 1) (max 0 M₁), by positivity, fun t ht => ?_⟩
  by_cases htB : t ≤ B
  · have hle := hM₁ t ⟨ht, htB⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
    exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))
  · push_neg at htB
    have hdist := hR t (le_trans (le_max_left R 1) htB.le)
    rw [Complex.dist_eq] at hdist
    have htri : ‖h t‖ ≤ ‖L‖ + 1 := by
      have := norm_sub_norm_le (h t) L
      linarith
    exact le_trans htri (le_max_left _ _)

lemma dampedPrimitive_integrable_and_memLp {a c c' : ℝ} {G : ℝ → ℂ}
    (hac' : a < c') (hc'c : c' < c)
    (hcont : ContinuousOn G (Ioi 0))
    (h0 : Tendsto G (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (hinf : Tendsto (dampedPrimitive a c' G) atTop (𝓝 0)) :
    Integrable (dampedPrimitive a c G) volume ∧ MemLp (dampedPrimitive a c G) 2 volume := by
  have hcont_dp : ContinuousOn (dampedPrimitive a c G) (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => Complex.ofReal (Real.exp (-(c - a) * t)) * G t) (Ioi 0) :=
      (by fun_prop : Continuous fun t : ℝ => Complex.ofReal (Real.exp (-(c - a) * t))).continuousOn.mul hcont
    exact h1.congr fun t ht => if_pos ht
  have hcont_dp' : ContinuousOn (dampedPrimitive a c' G) (Ici 1) := by
    have h1 : ContinuousOn (fun t : ℝ => Complex.ofReal (Real.exp (-(c' - a) * t)) * G t) (Ici 1) :=
      (by fun_prop : Continuous fun t : ℝ => Complex.ofReal (Real.exp (-(c' - a) * t))).continuousOn.mul
        (hcont.mono fun t ht => mem_Ioi.2 (lt_of_lt_of_le zero_lt_one (mem_Ici.1 ht)))
    exact h1.congr fun t ht => if_pos (lt_of_lt_of_le zero_lt_one (mem_Ici.1 ht))
  obtain ⟨M0, hM0_nn, hM0⟩ := bounded_on_Ioc_zero_one hcont h0
  obtain ⟨M1, hM1_nn, hM1⟩ := bounded_on_Ici_one hcont_dp' hinf
  have hmeas : AEStronglyMeasurable (dampedPrimitive a c G) volume := by
    have h1 : AEStronglyMeasurable (Set.indicator (Ioi 0) (dampedPrimitive a c G)) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2
        (hcont_dp.aestronglyMeasurable measurableSet_Ioi)
    refine h1.congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem ht]
    · have ht' : ¬ (0 < t) := ht
      simp [Set.indicator_of_notMem ht, dampedPrimitive, ht']
  have hbound_Ioc : ∀ t ∈ Ioc (0 : ℝ) 1, ‖dampedPrimitive a c G t‖ ≤ M0 := by
    intro t ht
    rw [dampedPrimitive, if_pos ht.1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(c - a) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ht.1]
    calc Real.exp (-(c - a) * t) * ‖G t‖ ≤ 1 * M0 :=
        mul_le_mul hexp (hM0 t ht) (norm_nonneg _) zero_le_one
      _ = M0 := one_mul _
  have hbound_Ioi : ∀ t ∈ Ioi (1 : ℝ), ‖dampedPrimitive a c G t‖ ≤ M1 * Real.exp (-(c - c') * t) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := mem_Ioi.1 ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hdp' := hM1 t (mem_Ici.2 ht1.le)
    rw [dampedPrimitive, if_pos ht0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hdp' ⊢
    have hexp_eq : Real.exp (-(c - a) * t) = Real.exp (-(c - c') * t) * Real.exp (-(c' - a) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq, mul_assoc]
    calc Real.exp (-(c - c') * t) * (Real.exp (-(c' - a) * t) * ‖G t‖)
        ≤ Real.exp (-(c - c') * t) * M1 :=
          mul_le_mul_of_nonneg_left hdp' (Real.exp_pos _).le
      _ = M1 * Real.exp (-(c - c') * t) := mul_comm _ _
  have hint_Ioc : IntegrableOn (dampedPrimitive a c G) (Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M0))
      hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ hbound_Ioc
  have hint_Ioi : IntegrableOn (dampedPrimitive a c G) (Ioi 1) volume := by
    have hexp_int : IntegrableOn (fun t : ℝ => M1 * Real.exp (-(c - c') * t)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(c - c') < 0) 1).const_mul M1
    refine hexp_int.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ hbound_Ioi
  have hint_Ioi0 : IntegrableOn (dampedPrimitive a c G) (Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
    exact hint_Ioc.union hint_Ioi
  have hint : Integrable (dampedPrimitive a c G) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hint_Ioi0
    refine hint_Ioi0.congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem ht]
    · have ht' : ¬ (0 < t) := ht
      simp [Set.indicator_of_notMem ht, dampedPrimitive, ht']
  have hmem2 : MemLp (dampedPrimitive a c G) 2 volume := by
    have hbound_all : ∀ t : ℝ, ‖dampedPrimitive a c G t‖ ≤ max M0 M1 := by
      intro t
      by_cases ht0 : 0 < t
      · by_cases ht1 : t ≤ 1
        · exact le_trans (hbound_Ioc t ⟨ht0, ht1⟩) (le_max_left _ _)
        · push_neg at ht1
          have hexp : Real.exp (-(c - c') * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith
          calc ‖dampedPrimitive a c G t‖ ≤ M1 * Real.exp (-(c - c') * t) := hbound_Ioi t ht1
            _ ≤ M1 * 1 := mul_le_mul_of_nonneg_left hexp hM1_nn
            _ = M1 := mul_one _
            _ ≤ max M0 M1 := le_max_right _ _
      · simp [dampedPrimitive, ht0, le_max_of_le_left hM0_nn]
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
    refine (hint.norm.const_mul (max M0 M1)).mono' (hmeas.norm.pow 2) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hbound_all t) (norm_nonneg _)
  exact ⟨hint, hmem2⟩

lemma fourier_dampedPrimitive_eq {a c : ℝ} {G : ℝ → ℂ} (y : ℝ) :
    𝓕 (dampedPrimitive a c G) y =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.mk c (2 * π * y) - (a : ℂ)) * (t : ℂ)) * G t := by
  rw [Real.fourier_eq', ← integral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have ht0 : 0 < t := mem_Ioi.1 ht
    rw [Set.indicator_of_mem ht, dampedPrimitive, if_pos ht0, smul_eq_mul, ← mul_assoc,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp [inner] <;> ring
  · have ht0 : ¬ (0 < t) := ht
    simp [Set.indicator_of_notMem ht, dampedPrimitive, ht0]

lemma continuousOn_of_ac_Ioi {G : ℝ → ℂ}
    (hG : ∀ u v : ℝ, 0 < u → u ≤ v → AbsolutelyContinuousOnInterval G u v) :
    ContinuousOn G (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  have hsub : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht0) (lt_add_one t)
  have hac := hG (t / 2) (t + 1) (half_pos ht0) (by linarith)
  have hcont := hac.continuousOn
  rw [uIcc_of_le (by linarith : t / 2 ≤ t + 1)] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds (half_lt_self ht0) (lt_add_one t))).continuousWithinAt

lemma continuous_verticalQuotient {a c : ℝ} {F : ℂ → ℂ} (hac : a < c)
    (hF : DifferentiableOn ℂ F {s : ℂ | a < s.re}) :
    Continuous (verticalQuotient a c F) := by
  have hz_cont : Continuous (fun y : ℝ => Complex.mk c (2 * π * y)) := by
    have : (fun y : ℝ => Complex.mk c (2 * π * y)) = fun y : ℝ => (c : ℂ) + (2 * π * y : ℂ) * Complex.I := by
      ext y; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hF_cont : Continuous (fun y : ℝ => F (Complex.mk c (2 * π * y))) := by
    refine hF.continuousOn.comp_continuous hz_cont fun y => ?_
    simpa using hac
  have hne : ∀ y : ℝ, Complex.mk c (2 * π * y) - (a : ℂ) ≠ 0 := by
    intro y h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  exact hF_cont.div (hz_cont.sub continuous_const) hne

lemma improperIntegral_of_G {a : ℝ} {G : ℝ → ℂ} {s : ℂ} (has : a < s.re)
    (hG_ac : ∀ u v : ℝ, 0 < u → u ≤ v → AbsolutelyContinuousOnInterval G u v)
    (hG_0 : Tendsto G (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (hG_inf : ∀ c : ℝ, a < c → Tendsto (dampedPrimitive a c G) atTop (𝓝 0)) :
    ImproperIntegralEq (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (Complex.exp ((a : ℂ) * (t : ℂ)) * deriv G t))
      ((s - (a : ℂ)) * 𝓕 (dampedPrimitive a s.re G) (s.im / (2 * π))) := by
  have hcont : ContinuousOn G (Ioi 0) := continuousOn_of_ac_Ioi hG_ac
  have hdp_int : Integrable (dampedPrimitive a s.re G) volume :=
    (dampedPrimitive_integrable_and_memLp (c' := (a + s.re) / 2)
      (by linarith) (by linarith) hcont hG_0 (hG_inf _ (by linarith))).1
  have hfun_eq : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (Complex.exp ((a : ℂ) * (t : ℂ)) * deriv G t)) =
      fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * deriv G t := by
    ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hfun_eq]
  have hint_Ioi0 : IntegrableOn (fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t) (Ioi 0) volume := by
    refine Integrable.mono (hdp_int.integrableOn (s := Ioi 0)) ?_ ?_
    · have h1 : ContinuousOn (fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t) (Ioi 0) :=
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ))).continuousOn.mul hcont
      exact h1.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht => ?_
      rw [dampedPrimitive, if_pos (mem_Ioi.1 ht), norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hre : (-(s - (a : ℂ)) * (t : ℂ)).re = -(s.re - a) * t := by simp
      rw [hre]
  have hint_Ioc : IntegrableOn (fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t) (Ioc 0 1) volume :=
    hint_Ioi0.mono_set Ioc_subset_Ioi_self
  have hint_Ioi1 : IntegrableOn (fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t) (Ioi 1) volume :=
    hint_Ioi0.mono_set (Ioi_subset_Ioi zero_le_one)
  refine ⟨?_, ?_⟩
  · intro u v hu huv
    exact (ac_complex_intervalIntegrable_deriv (hG_ac u v hu huv)).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(s - (a : ℂ)) * (t : ℂ))).continuousOn
  · refine ⟨Complex.exp (-(s - (a : ℂ)) * (1 : ℂ)) * G 1 +
        (s - (a : ℂ)) * ∫ t in Ioc (0 : ℝ) 1, Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t,
      -Complex.exp (-(s - (a : ℂ)) * (1 : ℂ)) * G 1 +
        (s - (a : ℂ)) * ∫ t in Ioi (1 : ℝ), Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t,
      ?_, ?_, ?_⟩
    · have h1 : Tendsto (fun u : ℝ => Complex.exp (-(s - (a : ℂ)) * (1 : ℂ)) * G 1 -
          Complex.exp (-(s - (a : ℂ)) * (u : ℂ)) * G u +
          (s - (a : ℂ)) * ∫ t in u..(1 : ℝ), Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t)
          (nhdsWithin 0 (Ioi 0))
          (𝓝 (Complex.exp (-(s - (a : ℂ)) * (1 : ℂ)) * G 1 -
            Complex.exp (-(s - (a : ℂ)) * ((0 : ℝ) : ℂ)) * 0 +
            (s - (a : ℂ)) * ∫ t in Ioc (0 : ℝ) 1, Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t)) := by
        refine (tendsto_const_nhds.sub ?_).add
          (tendsto_const_nhds.mul (tendsto_intervalIntegral_Ioc_zero_one hint_Ioc))
        have hexp0 : Tendsto (fun u : ℝ => Complex.exp (-(s - (a : ℂ)) * (u : ℂ)))
            (nhdsWithin 0 (Ioi 0)) (𝓝 (Complex.exp (-(s - (a : ℂ)) * ((0 : ℝ) : ℂ)))) :=
          (by fun_prop : Continuous fun u : ℝ => Complex.exp (-(s - (a : ℂ)) * (u : ℂ))).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact hexp0.mul hG_0
      simp only [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
      exact (ac_complex_integral_exp_mul_deriv (hG_ac u 1 hu.1 hu.2.le)).symm
    · have hterm : Tendsto (fun v : ℝ => Complex.exp (-(s - (a : ℂ)) * (v : ℂ)) * G v) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdp0 := (tendsto_zero_iff_norm_tendsto_zero.1 (hG_inf s.re has))
        refine hdp0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
        rw [dampedPrimitive, if_pos hv, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hre : (-(s - (a : ℂ)) * (v : ℂ)).re = -(s.re - a) * v := by simp
        rw [hre]
      have h2 : Tendsto (fun v : ℝ => Complex.exp (-(s - (a : ℂ)) * (v : ℂ)) * G v -
          Complex.exp (-(s - (a : ℂ)) * (1 : ℂ)) * G 1 +
          (s - (a : ℂ)) * ∫ t in (1 : ℝ)..v, Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t)
          atTop
          (𝓝 (0 - Complex.exp (-(s - (a : ℂ)) * (1 : ℂ)) * G 1 +
            (s - (a : ℂ)) * ∫ t in Ioi (1 : ℝ), Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t)) :=
        (hterm.sub tendsto_const_nhds).add
          (tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 1 hint_Ioi1 tendsto_id))
      rw [zero_sub, ← neg_mul] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      exact (ac_complex_integral_exp_mul_deriv (hG_ac 1 v zero_lt_one hv)).symm
    · have hs_eq : Complex.mk s.re (2 * π * (s.im / (2 * π))) = s := by
        apply Complex.ext
        · rfl
        · simp [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
      rw [fourier_dampedPrimitive_eq, hs_eq]
      have hunion : (∫ t in Ioc (0 : ℝ) 1, Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t) +
          (∫ t in Ioi (1 : ℝ), Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t) =
          ∫ t in Ioi (0 : ℝ), Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * G t := by
        rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_Ioc hint_Ioi1,
          Ioc_union_Ioi_eq_Ioi zero_le_one]
      linear_combination (s - (a : ℂ)) * hunion

end OMA.P_mo_275942

open OMA.P_mo_275942 Filter MeasureTheory Set FourierTransform
open scoped Topology Real

theorem OMA.solution : type_of% @OMA.S_mo_275942.main := by
  intro a F hF
  constructor
  · rintro ⟨f, hf⟩
    have hs0 : a < ((a + 1 : ℝ) : ℂ).re := by simp
    obtain ⟨hk0_int, l0, r0, hl0, hr0, _⟩ := hf ((a + 1 : ℝ) : ℂ) hs0
    let k0 : ℝ → ℂ := fun t => Complex.exp (-((a + 1 : ℝ) : ℂ) * (t : ℂ)) * f t
    let ga : ℝ → ℂ := fun t => Complex.exp (-(a : ℂ) * (t : ℂ)) * f t
    have hga_eq : ∀ t : ℝ, ga t = Complex.exp (t : ℂ) * k0 t := by
      intro t; simp only [ga, k0]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hga_int : ∀ u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable ga volume u v := by
      intro u v hu huv
      have : ga = fun t : ℝ => Complex.exp (t : ℂ) * k0 t := funext hga_eq
      rw [this]
      exact (hk0_int u v hu huv).continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (t : ℂ)).continuousOn
    let K : ℝ → ℂ := fun t => ∫ x in t..(1 : ℝ), k0 x
    have hK_ac : ∀ u : ℝ, 0 < u → u ≤ 1 → AbsolutelyContinuousOnInterval K u 1 := by
      intro u hu hu1
      have h1 := intervalIntegrable_complex_ac_integral (c := 1) (hk0_int u 1 hu hu1) (by simp)
      refine ac_congr h1.neg fun t _ => ?_
      simp only [K, k0, Pi.neg_apply, intervalIntegral.integral_symm 1 t, neg_neg]
    have hK_cont : ContinuousOn K (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hac : AbsolutelyContinuousOnInterval (fun x => ∫ y in (t / 2)..x, k0 y) (t / 2) (t + 1) :=
        intervalIntegrable_complex_ac_integral (hk0_int (t / 2) (t + 1) (half_pos ht0) (by linarith))
          (by simp [uIcc_of_le (by linarith : t / 2 ≤ t + 1)]; linarith)
      have hcont_on := hac.continuousOn
      rw [uIcc_of_le (by linarith : t / 2 ≤ t + 1)] at hcont_on
      have hcont := hcont_on.continuousAt (Icc_mem_nhds (half_lt_self ht0) (lt_add_one t))
      have hconst : ContinuousAt (fun x => (∫ y in (t / 2)..(1 : ℝ), k0 y) - ∫ y in (t / 2)..x, k0 y) t :=
        continuousAt_const.sub hcont
      have heq : (fun x => (∫ y in (t / 2)..(1 : ℝ), k0 y) - ∫ y in (t / 2)..x, k0 y) =ᶠ[𝓝 t] K := by
        filter_upwards [Ioo_mem_nhds (half_lt_self ht0) (lt_add_one t)] with x hx
        have h1 : IntervalIntegrable k0 volume (t / 2) x :=
          hk0_int (t / 2) x (half_pos ht0) hx.1.le
        have h2 : IntervalIntegrable k0 volume x 1 := by
          rcases le_total x 1 with hle | hle
          · exact hk0_int x 1 (lt_trans (half_pos ht0) hx.1) hle
          · exact (hk0_int 1 x zero_lt_one hle).symm
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        simp [K]
      exact (hconst.congr heq).continuousWithinAt
    have hK_int_Ioc : IntegrableOn (fun t : ℝ => Complex.exp (t : ℂ) * K t) (Ioc 0 1) volume := by
      have hKl0 : Tendsto (fun t => K t - l0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa only [sub_self] using hl0.sub (tendsto_const_nhds (x := l0))
      obtain ⟨M, hMnn, hM⟩ := bounded_on_Ioc_zero_one (h := fun t => K t - l0)
        (hK_cont.sub continuousOn_const) hKl0
      have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖Complex.exp (t : ℂ) * K t‖ ≤ Real.exp 1 * (M + ‖l0‖) := by
        intro t ht
        rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
        have hKt : ‖K t‖ ≤ M + ‖l0‖ := by
          have := hM t ht
          have htri := norm_sub_norm_le (K t) l0
          linarith
        exact mul_le_mul (Real.exp_le_exp.2 ht.2) hKt (norm_nonneg _) (Real.exp_pos 1).le
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.exp 1 * (M + ‖l0‖)))
        (((by fun_prop : Continuous fun t : ℝ => Complex.exp (t : ℂ)).continuousOn.mul
          hK_cont).aestronglyMeasurable measurableSet_Ioi |>.mono_set Ioc_subset_Ioi_self) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ hbound
    let L0 : ℂ := l0 + ∫ t in Ioc (0 : ℝ) 1, Complex.exp (t : ℂ) * K t
    have hga_lim0 : Tendsto (fun u : ℝ => ∫ t in u..(1 : ℝ), ga t) (nhdsWithin 0 (Ioi 0)) (𝓝 L0) := by
      have h1 : Tendsto (fun u : ℝ => Complex.exp (u : ℂ) * K u +
          ∫ t in u..(1 : ℝ), Complex.exp (t : ℂ) * K t) (nhdsWithin 0 (Ioi 0))
          (𝓝 (Complex.exp ((0 : ℝ) : ℂ) * l0 +
            ∫ t in Ioc (0 : ℝ) 1, Complex.exp (t : ℂ) * K t)) :=
        (((by fun_prop : Continuous fun u : ℝ => Complex.exp (u : ℂ)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).mul hl0).add (tendsto_intervalIntegral_Ioc_zero_one hK_int_Ioc)
      simp only [Complex.ofReal_zero, Complex.exp_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
      have hibp := ac_complex_integral_exp_mul_deriv (w := (-1 : ℂ)) (hK_ac u hu.1 hu.2.le)
      have hK1 : K 1 = 0 := by simp [K]
      rw [hK1] at hibp
      simp only [neg_neg, one_mul, neg_mul, mul_zero, zero_sub] at hibp
      have hderivK : ∫ t in u..(1 : ℝ), Complex.exp (t : ℂ) * deriv K t =
          -∫ t in u..(1 : ℝ), ga t := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr_ae
        have hae := (hk0_int u 1 hu.1 hu.2.le).ae_hasDerivAt_integral
        filter_upwards [hae] with t ht hmem
        have hmem' : t ∈ uIcc u 1 := uIoc_subset_uIcc hmem
        have hderiv1 : HasDerivAt (fun x => ∫ y in (1 : ℝ)..x, k0 y) (k0 t) t :=
          ht hmem' 1 (by simp)
        have hderivK' : HasDerivAt K (-k0 t) t := by
          have : K = fun x => -(∫ y in (1 : ℝ)..x, k0 y) := by
            ext x; simp [K, intervalIntegral.integral_symm 1 x]
          rw [this]; exact hderiv1.neg
        rw [hderivK'.deriv, hga_eq t]
        ring
      rw [hderivK] at hibp
      linear_combination hibp
    let G : ℝ → ℂ := fun t => L0 + ∫ x in (1 : ℝ)..t, ga x
    have hG_ac : ∀ u v : ℝ, 0 < u → u ≤ v → AbsolutelyContinuousOnInterval G u v := by
      intro u v hu huv
      have h1 : AbsolutelyContinuousOnInterval (fun t => ∫ x in u..t, ga x) u v :=
        intervalIntegrable_complex_ac_integral (hga_int u v hu huv) (by simp)
      refine ac_congr (h1.add (contDiffOn_const (c := L0 + ∫ x in (1 : ℝ)..u, ga x)).absolutelyContinuousOnInterval)
        fun t ht => ?_
      simp only [Pi.add_apply, G]
      have h1u : IntervalIntegrable ga volume 1 u := by
        rcases le_total 1 u with hle | hle
        · exact hga_int 1 u zero_lt_one hle
        · exact (hga_int u 1 hu hle).symm
      have hut : IntervalIntegrable ga volume u t :=
        (hga_int u v hu huv).mono_set (uIcc_subset_uIcc (by simp) ht)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1u hut]
      ring
    have hG_0 : Tendsto G (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => L0 - ∫ x in t..(1 : ℝ), ga x) (nhdsWithin 0 (Ioi 0)) (𝓝 (L0 - L0)) :=
        tendsto_const_nhds.sub hga_lim0
      rw [sub_self] at h1
      refine h1.congr fun t => ?_
      simp [G, intervalIntegral.integral_symm t 1, sub_eq_add_neg]
    have hG_inf : ∀ c : ℝ, a < c → Tendsto (dampedPrimitive a c G) atTop (𝓝 0) := by
      intro c hac
      let b : ℝ := (a + c) / 2
      have hab : a < b := by dsimp [b]; linarith
      have hbc : b < c := by dsimp [b]; linarith
      have hsb : a < (b : ℂ).re := by simpa using hab
      obtain ⟨hkb_int, lb, rb, hlb, hrb, _⟩ := hf (b : ℂ) hsb
      let kb : ℝ → ℂ := fun t => Complex.exp (-(b : ℂ) * (t : ℂ)) * f t
      let H : ℝ → ℂ := fun v => ∫ x in (1 : ℝ)..v, kb x
      have hH_cont : ContinuousOn H (Ici 1) := by
        intro v hv
        have hv1 : (1 : ℝ) ≤ v := hv
        have hac := intervalIntegrable_complex_ac_integral (c := 1)
          (hkb_int 1 (v + 1) zero_lt_one (by linarith))
          (by simp [uIcc_of_le (by linarith : (1 : ℝ) ≤ v + 1)]; linarith)
        have hcont := hac.continuousOn
        rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ v + 1)] at hcont
        exact (hcont v ⟨hv1, by linarith⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 1) (Iio_mem_nhds (lt_add_one v)))
            fun x hx => ⟨hx.1, hx.2.le⟩)
      obtain ⟨M, hMnn, hM⟩ := bounded_on_Ici_one hH_cont hrb
      have hbound : ∀ v : ℝ, 1 ≤ v → ‖dampedPrimitive a c G v‖ ≤
          (‖G 1‖ + 2 * M) * Real.exp (-(c - b) * v) := by
        intro v hv
        have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv
        have hH_ac : AbsolutelyContinuousOnInterval H 1 v :=
          intervalIntegrable_complex_ac_integral (hkb_int 1 v zero_lt_one hv) (by simp)
        have hibp := ac_complex_integral_exp_mul_deriv (w := -((b - a : ℝ) : ℂ)) hH_ac
        have hH1 : H 1 = 0 := by simp [H]
        rw [hH1] at hibp
        simp only [neg_neg, mul_zero, sub_zero] at hibp
        have hderivH : ∫ t in (1 : ℝ)..v, Complex.exp (((b - a : ℝ) : ℂ) * (t : ℂ)) * deriv H t =
            G v - G 1 := by
          have hGsub : G v - G 1 = ∫ t in (1 : ℝ)..v, ga t := by simp [G]
          rw [hGsub]
          apply intervalIntegral.integral_congr_ae
          filter_upwards [(hkb_int 1 v zero_lt_one hv).ae_hasDerivAt_integral] with t ht hmem
          have h1 : HasDerivAt H (kb t) t := ht (uIoc_subset_uIcc hmem) 1 (by simp)
          rw [h1.deriv]
          simp only [ga, kb]
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hderivH] at hibp
        have hnorm_int : ‖∫ t in (1 : ℝ)..v, Complex.exp (((b - a : ℝ) : ℂ) * (t : ℂ)) * H t‖ ≤
            ∫ t in (1 : ℝ)..v, Real.exp ((b - a) * t) * M := by
          refine intervalIntegral.norm_integral_le_of_norm_le hv ?_ ?_
          · filter_upwards with t ht
            rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
            exact mul_le_mul_of_nonneg_left (hM t ht.1.le) (Real.exp_pos _).le
          · exact (by fun_prop : Continuous fun t : ℝ => Real.exp ((b - a) * t) * M).intervalIntegrable 1 v
        have hint_eval : ∫ t in (1 : ℝ)..v, Real.exp ((b - a) * t) * M =
            M * (Real.exp ((b - a) * v) - Real.exp ((b - a) * 1)) / (b - a) := by
          rw [intervalIntegral.integral_mul_const]
          have hba : b - a ≠ 0 := by linarith
          have hftc : ∫ t in (1 : ℝ)..v, Real.exp ((b - a) * t) =
              Real.exp ((b - a) * v) / (b - a) - Real.exp ((b - a) * 1) / (b - a) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ => Real.exp ((b - a) * t) / (b - a)) (fun x _ => ?_)
              ((by fun_prop : Continuous fun t : ℝ => Real.exp ((b - a) * t)).intervalIntegrable 1 v)
            have h1 : HasDerivAt (fun t : ℝ => Real.exp ((b - a) * t)) (Real.exp ((b - a) * x) * (b - a)) x := by
              simpa using ((hasDerivAt_id x).const_mul (b - a)).exp
            simpa [mul_div_cancel_right₀ _ hba] using h1.div_const (b - a)
          rw [hftc]; ring
        have hnorm_sub : ‖G v - G 1‖ ≤ 2 * M * Real.exp ((b - a) * v) := by
          rw [hibp]
          calc ‖Complex.exp (((b - a : ℝ) : ℂ) * (v : ℂ)) * H v +
                -((b - a : ℝ) : ℂ) * ∫ t in (1 : ℝ)..v, Complex.exp (((b - a : ℝ) : ℂ) * (t : ℂ)) * H t‖
              ≤ ‖Complex.exp (((b - a : ℝ) : ℂ) * (v : ℂ)) * H v‖ +
                ‖-((b - a : ℝ) : ℂ) * ∫ t in (1 : ℝ)..v, Complex.exp (((b - a : ℝ) : ℂ) * (t : ℂ)) * H t‖ :=
                norm_add_le _ _
            _ ≤ Real.exp ((b - a) * v) * M + (b - a) * (M * (Real.exp ((b - a) * v) - Real.exp ((b - a) * 1)) / (b - a)) := by
                gcongr
                · rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
                  exact mul_le_mul_of_nonneg_left (hM v hv) (Real.exp_pos _).le
                · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
                  gcongr
                  exact hnorm_int.trans_eq hint_eval
            _ = M * Real.exp ((b - a) * v) + M * (Real.exp ((b - a) * v) - Real.exp ((b - a) * 1)) := by
                have hba : b - a ≠ 0 := by linarith
                field_simp
            _ ≤ 2 * M * Real.exp ((b - a) * v) := by
                have : 0 ≤ M * Real.exp ((b - a) * 1) := mul_nonneg hMnn (Real.exp_pos _).le
                linarith
        have hGv : ‖G v‖ ≤ (‖G 1‖ + 2 * M) * Real.exp ((b - a) * v) := by
          have h1 : ‖G v‖ ≤ ‖G 1‖ + ‖G v - G 1‖ := by
            have := norm_sub_norm_le (G v) (G 1); linarith
          have hexp1 : 1 ≤ Real.exp ((b - a) * v) := by
            rw [Real.one_le_exp_iff]; nlinarith
          nlinarith [norm_nonneg (G 1)]
        rw [dampedPrimitive, if_pos hv0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(c - a) * v) * ‖G v‖
            ≤ Real.exp (-(c - a) * v) * ((‖G 1‖ + 2 * M) * Real.exp ((b - a) * v)) :=
              mul_le_mul_of_nonneg_left hGv (Real.exp_pos _).le
          _ = (‖G 1‖ + 2 * M) * (Real.exp (-(c - a) * v) * Real.exp ((b - a) * v)) := by ring
          _ = (‖G 1‖ + 2 * M) * Real.exp (-(c - b) * v) := by
              rw [← Real.exp_add]; congr 2; ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_ge_atTop (1 : ℝ) |>.mono hbound) ?_
      have h0 : Tendsto (fun v : ℝ => Real.exp (-(c - b) * v)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using h0.const_mul (‖G 1‖ + 2 * M)
    refine ⟨G, hG_ac, hG_0, fun c hac => ⟨hG_inf c hac, ?_⟩⟩
    obtain ⟨hdp1, hdp2⟩ := dampedPrimitive_integrable_and_memLp (a := a) (c := c) (c' := (a + c) / 2)
      (by linarith) (by linarith) (continuousOn_of_ac_Ioi hG_ac) hG_0 (hG_inf _ (by linarith))
    have hfour_eq : 𝓕 (dampedPrimitive a c G) = verticalQuotient a c F := by
      ext y
      let z : ℂ := Complex.mk c (2 * π * y)
      have hz_re : z.re = c := rfl
      have hz_im : z.im / (2 * π) = y := by
        simp [z, mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
      have hG_imp := improperIntegral_of_G (a := a) (G := G) (s := z) (by simpa [z] using hac)
        hG_ac hG_0 hG_inf
      have hf_imp := hf z (by simpa [z] using hac)
      have hcongr_u : ∀ u : ℝ, 0 < u → u ≤ 1 →
          ∫ t in u..(1 : ℝ), Complex.exp (-z * (t : ℂ)) * (Complex.exp ((a : ℂ) * (t : ℂ)) * deriv G t) =
          ∫ t in u..(1 : ℝ), Complex.exp (-z * (t : ℂ)) * f t := by
        intro u hu hu1
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(hga_int u 1 hu hu1).ae_hasDerivAt_integral] with t ht hmem
        have h1 : HasDerivAt G (ga t) t := by
          have := (ht (uIoc_subset_uIcc hmem) 1 (by simp)).const_add L0
          exact this
        rw [h1.deriv]
        simp only [ga]
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; ring
      have hcongr_v : ∀ v : ℝ, 1 ≤ v →
          ∫ t in (1 : ℝ)..v, Complex.exp (-z * (t : ℂ)) * (Complex.exp ((a : ℂ) * (t : ℂ)) * deriv G t) =
          ∫ t in (1 : ℝ)..v, Complex.exp (-z * (t : ℂ)) * f t := by
        intro v hv
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(hga_int 1 v zero_lt_one hv).ae_hasDerivAt_integral] with t ht hmem
        have h1 : HasDerivAt G (ga t) t := by
          have := (ht (uIoc_subset_uIcc hmem) 1 (by simp)).const_add L0
          exact this
        rw [h1.deriv]
        simp only [ga]
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; ring
      obtain ⟨_, l1, r1, hl1, hr1, hlr1⟩ := hG_imp
      obtain ⟨_, l2, r2, hl2, hr2, hlr2⟩ := hf_imp
      have hl_eq : l1 = l2 := tendsto_nhds_unique hl1
        (hl2.congr' (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
                        exact (hcongr_u u hu.1 hu.2.le).symm))
      have hr_eq : r1 = r2 := tendsto_nhds_unique hr1
        (hr2.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
                        exact (hcongr_v v hv).symm))
      have hFz : (z - (a : ℂ)) * 𝓕 (dampedPrimitive a c G) y = F z := by
        rw [← hz_re, ← hz_im, ← hlr1, hl_eq, hr_eq, hlr2]
      have hza_ne : z - (a : ℂ) ≠ 0 := by
        intro h
        have hre := congr_arg Complex.re h
        simp [z] at hre
        linarith
      simp only [verticalQuotient]
      exact (eq_div_iff_mul_eq hza_ne).2 (by rw [mul_comm]; exact hFz)
    have hae := lp_fourier_ae_eq_fourier hdp1 hdp2
    rw [hfour_eq] at hae
    have hmem : MemLp (verticalQuotient a c F) 2 volume :=
      (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ) (hdp2.toLp (dampedPrimitive a c G)))).ae_eq hae
    refine ⟨hmem, ?_⟩
    have htoLp : hmem.toLp (verticalQuotient a c F) =
        (Lp.fourierTransformₗᵢ ℝ ℂ) (hdp2.toLp (dampedPrimitive a c G)) := by
      apply Lp.ext
      exact hmem.coeFn_toLp.trans hae.symm
    rw [htoLp, (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply]
    exact hdp2.coeFn_toLp.symm
  · rintro ⟨G, hG_ac, hG_0, hG_c⟩
    refine ⟨fun t => Complex.exp ((a : ℂ) * (t : ℂ)) * deriv G t, fun s has => ?_⟩
    have hG_inf : ∀ c : ℝ, a < c → Tendsto (dampedPrimitive a c G) atTop (𝓝 0) :=
      fun c hac => (hG_c c hac).1
    have hcont : ContinuousOn G (Ioi 0) := continuousOn_of_ac_Ioi hG_ac
    obtain ⟨hdp1, hdp2⟩ := dampedPrimitive_integrable_and_memLp (a := a) (c := s.re) (c' := (a + s.re) / 2)
      (by linarith) (by linarith) hcont hG_0 (hG_inf _ (by linarith))
    obtain ⟨hmem, hdp_ae⟩ := (hG_c s.re has).2
    have htoLp : hdp2.toLp (dampedPrimitive a s.re G) =
        (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmem.toLp (verticalQuotient a s.re F)) := by
      apply Lp.ext
      exact hdp2.coeFn_toLp.trans hdp_ae
    have hfour_lp : (Lp.fourierTransformₗᵢ ℝ ℂ) (hdp2.toLp (dampedPrimitive a s.re G)) =
        hmem.toLp (verticalQuotient a s.re F) := by
      rw [htoLp, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    have hae_four : 𝓕 (dampedPrimitive a s.re G) =ᵐ[volume] verticalQuotient a s.re F := by
      have h1 := (lp_fourier_ae_eq_fourier hdp1 hdp2).symm
      rw [hfour_lp] at h1
      exact h1.trans hmem.coeFn_toLp
    have hcont_four : Continuous (𝓕 (dampedPrimitive a s.re G)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hdp1
    have hcont_vq : Continuous (verticalQuotient a s.re F) :=
      continuous_verticalQuotient has hF
    have hfour_eq : 𝓕 (dampedPrimitive a s.re G) = verticalQuotient a s.re F :=
      (hcont_four.ae_eq_iff_eq volume hcont_vq).1 hae_four
    have himp := improperIntegral_of_G has hG_ac hG_0 hG_inf
    rw [hfour_eq] at himp
    have hs_eq : Complex.mk s.re (2 * π * (s.im / (2 * π))) = s := by
      apply Complex.ext
      · rfl
      · simp [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
    have hza_ne : s - (a : ℂ) ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
    have hval : (s - (a : ℂ)) * verticalQuotient a s.re F (s.im / (2 * π)) = F s := by
      simp only [verticalQuotient, hs_eq]
      exact mul_div_cancel₀ _ hza_ne
    rwa [hval] at himp
