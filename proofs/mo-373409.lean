import OMAStatements.S_mo_373409

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace OMA.P_mo_373409

open OMA.S_mo_373409

private noncomputable def line : ℝ ≃ₗᵢ[ℝ] Spacetime 0 :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem time_line (t : ℝ) : time (line t) = t := by
  exact OrthonormalBasis.singleton_repr t (0 : Fin 1)

private noncomputable def bump : ContDiffBump (0 : Spacetime 0) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def test : SchwartzMap (Spacetime 0) ℂ :=
  (bump.hasCompactSupport.comp_left (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private noncomputable def profile (ε t : ℝ) : ℝ :=
  (t ^ 4 + (ε * t) ^ 2) ^ (-(1 / 4) : ℝ) * bump (line t)

private theorem profile_nonneg (ε t : ℝ) : 0 ≤ profile ε t :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) bump.nonneg

private theorem profile_measurable (ε : ℝ) : Measurable (profile ε) := by
  have hr : Measurable (fun x : ℝ => x ^ (-(1 / 4) : ℝ)) := by
    apply measurable_of_continuousOn_compl_singleton 0
    intro x hx
    exact (Real.continuousAt_rpow_const x _ (.inl hx)).continuousWithinAt
  have hp : Continuous (fun t : ℝ => t ^ 4 + (ε * t) ^ 2) := by fun_prop
  exact (hr.comp hp.measurable).mul (bump.continuous.comp line.continuous).measurable

private theorem kernel_line (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    kernel (1 / 4) (1 / 4) ε (line t) * test (line t) = (profile ε t : ℂ) := by
  have hs : spatialSq (line t) = 0 := by simp [spatialSq]
  have hb : test (line t) = (bump (line t) : ℂ) := rfl
  rw [hb]
  unfold profile
  push_cast
  congr 1
  unfold kernel
  simp only [hs, zero_sub, time_line]
  let z : ℂ := ((-(t ^ 2) : ℝ) : ℂ) + ((ε * t : ℝ) : ℂ) * Complex.I
  let w : ℝ := -(1 / 4)
  have hconj : conj z = ((-(t ^ 2) : ℝ) : ℂ) - ((ε * t : ℝ) : ℂ) * Complex.I := by
    simp [z, Complex.conj_I, sub_eq_add_neg]
  simp only [← Complex.ofReal_neg]
  change (((-(t ^ 2) : ℝ) : ℂ) - ((ε * t : ℝ) : ℂ) * Complex.I) ^ (w : ℂ) *
    z ^ (w : ℂ) = _
  rw [← hconj]
  by_cases ht : t = 0
  · subst t
    have hw : w ≠ 0 := by norm_num [w]
    have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    simp [z, Complex.zero_cpow hw']
  have hzIm : z.im = ε * t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hzarg : z.arg ≠ Real.pi := by
    intro ha
    have hi := (Complex.arg_eq_pi_iff.mp ha).2
    exact mul_ne_zero hε.ne' ht (hzIm ▸ hi)
  rw [Complex.conj_cpow z _ hzarg, Complex.conj_ofReal, ← Complex.normSq_eq_conj_mul_self]
  have hzRe : z.re = -(t ^ 2) := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, sub_zero, add_zero]
  have hn : ‖z‖ ^ 2 = t ^ 4 + (ε * t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzRe, hzIm]
    ring
  congr 1
  rw [Complex.normSq_eq_norm_sq, Complex.norm_cpow_real,
    ← Real.rpow_mul_natCast (norm_nonneg _) w 2, ← hn,
    ← Real.rpow_natCast_mul (norm_nonneg _) 2 (-(1 / 4 : ℝ))]
  norm_num [w]

private theorem profile_limit (t : ℝ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (profile ε t))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (profile 0 t))) := by
  by_cases ht : t = 0
  · subst t
    simp [profile, Real.zero_rpow (by norm_num : (-(1 / 4) : ℝ) ≠ 0)]
  have hp : Continuous (fun ε : ℝ => t ^ 4 + (ε * t) ^ 2) := by fun_prop
  have hpow : ContinuousAt (fun x : ℝ => x ^ (-(1 / 4) : ℝ)) (t ^ 4 + (0 * t) ^ 2) :=
    Real.continuousAt_rpow_const _ _ (.inl (by
      simpa using pow_ne_zero 4 ht))
  have hcomp : ContinuousAt ((fun x : ℝ => x ^ (-(1 / 4) : ℝ)) ∘
      (fun ε : ℝ => t ^ 4 + (ε * t) ^ 2)) 0 :=
    hpow.comp (f := fun ε : ℝ => t ^ 4 + (ε * t) ^ 2) (hp.continuousAt (x := 0))
  have hc : ContinuousAt (fun ε : ℝ => profile ε t) 0 :=
    hcomp.mul continuousAt_const
  exact ((ENNReal.continuous_ofReal.continuousAt.comp hc).tendsto).mono_left nhdsWithin_le_nhds

private theorem profile_zero_not_integrable : ¬ Integrable (profile 0) := by
  intro hi
  apply (not_lt_of_ge (le_refl (-1 : ℝ)))
  apply (intervalIntegral.integrableOn_Ioo_rpow_iff (t := 1) zero_lt_one).mp
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioo
  intro t ht
  have hb : bump (line t) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, line.norm_map, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le
  simp only [profile, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, hb, mul_one]
  rw [← Real.rpow_natCast_mul ht.1.le 4 (-(1 / 4 : ℝ))]
  norm_num

private theorem no_limit :
    ¬ ∃ T : TemperedDistribution (Spacetime 0) ℂ,
      ∀ φ : SchwartzMap (Spacetime 0) ℂ,
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable
          (fun x => kernel (1 / 4) (1 / 4) ε x * φ x)) ∧
        Tendsto (fun ε => ∫ x, kernel (1 / 4) (1 / 4) ε x * φ x)
          (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) := by
  rintro ⟨T, hT⟩
  let F : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ ε in F, 0 < ε := eventually_mem_nhdsWithin
  have hemb := line.toMeasurableEquiv.measurableEmbedding
  have hmeas := line.measurePreserving
  have hpair : ∀ᶠ ε in F,
      (∫⁻ t, ENNReal.ofReal (profile ε t)) =
        ENNReal.ofReal ((∫ x, kernel (1 / 4) (1 / 4) ε x * test x).re) := by
    filter_upwards [(hT test).1, hpos] with ε hi hε
    have hc : Integrable (fun t => (profile ε t : ℂ)) := by
      have hk := (hmeas.integrable_comp_emb hemb).mpr hi
      exact hk.congr (ae_of_all _ (kernel_line ε hε))
    have hr : Integrable (profile ε) := by simpa using hc.re
    have hEq : (∫ t, (profile ε t : ℂ)) =
        ∫ x, kernel (1 / 4) (1 / 4) ε x * test x := by
      rw [← hmeas.integral_comp hemb]
      exact integral_congr_ae (ae_of_all _ fun t => (kernel_line ε hε t).symm)
    rw [← ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ (profile_nonneg ε)),
      ← hEq, integral_complex_ofReal, Complex.ofReal_re]
  have hlim : Tendsto (fun ε => ∫⁻ t, ENNReal.ofReal (profile ε t)) F
      (𝓝 (ENNReal.ofReal (T test).re)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (hT test).2)).congr' (hpair.mono fun _ h => h.symm)
  have hfatou := lintegral_liminf_le (u := F) (μ := volume)
    (f := fun ε t => ENNReal.ofReal (profile ε t))
    (fun ε => (profile_measurable ε).ennreal_ofReal)
  have hpointwise (t : ℝ) :
      liminf (fun ε => ENNReal.ofReal (profile ε t)) F = ENNReal.ofReal (profile 0 t) :=
    (profile_limit t).liminf_eq
  have hbound : (∫⁻ t, ENNReal.ofReal (profile 0 t)) ≤ ENNReal.ofReal (T test).re := by
    simpa only [hpointwise, hlim.liminf_eq] using hfatou
  exact profile_zero_not_integrable
    ((lintegral_ofReal_ne_top_iff_integrable (profile_measurable 0).aestronglyMeasurable
      (ae_of_all _ (profile_nonneg 0))).mp
      ((lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne))

end OMA.P_mo_373409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373409.main) := by
  intro h
  obtain ⟨a, b, c, hd, _⟩ := h 0
  obtain ⟨T, hT, _⟩ := hd (1 / 4) (1 / 4)
  exact OMA.P_mo_373409.no_limit ⟨T, hT⟩
