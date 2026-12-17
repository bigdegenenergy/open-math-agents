import OMAStatements.S_mo_511470

open OMA.S_mo_511470
open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped Distributions SchwartzMap ContDiff

namespace OMA.P_mo_511470

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pair_eq_inner (φ : 𝓢(E, ℂ)) (z : Lp ℂ 2 (volume : Measure E)) :
    (z : 𝓢'(E, ℂ)) φ = inner ℂ (((φ.memLp 2 volume).star).toLp _) z := by
  rw [Lp.toTemperedDistribution_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((φ.memLp 2 volume).star).coeFn_toLp] with x hx
  rw [hx]
  simp [mul_comm]

theorem norm_star_toLp (φ : 𝓢(E, ℂ)) :
    ‖((φ.memLp 2 volume).star).toLp _‖ = ‖φ.toLp 2 volume‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae (φ.coeFn_toLp 2 volume), eLpNorm_star]

theorem closure_L2 (z : ℕ → Lp ℂ 2 (volume : Measure E)) (C : ℝ) (hC : ∀ k, ‖z k‖ ≤ C)
    (T : 𝓢'(E, ℂ)) (hT : Tendsto (fun k => (z k : 𝓢'(E, ℂ))) atTop (𝓝 T)) :
    ∃ g : Lp ℂ 2 (volume : Measure E), T = g := by
  have hpt : ∀ φ, Tendsto (fun k => (z k : 𝓢'(E, ℂ)) φ) atTop (𝓝 (T φ)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hT
  let e : 𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
  let f : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => T φ
      map_add' := fun a b => map_add T a b
      map_smul' := fun c a => map_smul T c a }
  have hbd : ∀ φ : 𝓢(E, ℂ), ‖f φ‖ ≤ C * ‖e φ‖ := by
    intro φ
    refine le_of_tendsto (hpt φ).norm (Eventually.of_forall fun k => ?_)
    rw [pair_eq_inner]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_star_toLp]
    have h1 := hC k
    have h2 := norm_nonneg (φ.toLp 2 volume)
    change ‖φ.toLp 2 volume‖ * ‖z k‖ ≤ C * ‖φ.toLp 2 volume‖
    nlinarith
  have hdense : DenseRange e := by
    have := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) (by norm_num)
    exact this
  let ℓ : Lp ℂ 2 (volume : Measure E) →L[ℂ] ℂ := f.extendOfNorm e
  let g' := (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure E))).symm ℓ
  refine ⟨((Lp.memLp g').star).toLp _, ?_⟩
  ext φ
  have h1 : T φ = ℓ (e φ) := (LinearMap.extendOfNorm_eq hdense ⟨C, hbd⟩ φ).symm
  rw [h1, ← InnerProductSpace.toDual_symm_apply, MeasureTheory.L2.inner_def,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [((Lp.memLp g').star).coeFn_toLp, φ.coeFn_toLp 2 volume] with x hx hφ
  change inner ℂ (g' x) ((φ.toLp 2 volume) x) = _
  rw [hx, hφ]
  simp

theorem rho_mul (r : ℝ) : ((fun x : E => ((((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ)) : ℂ)) *
    (fun x : E => ((((1 + ‖x‖ ^ 2) ^ (-r / 2) : ℝ)) : ℂ))) = fun _ => (1 : ℂ) := by
  funext x
  simp only [Pi.mul_apply]
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  simp [neg_div]

theorem rho_memLp (r : ℝ) (hr : 0 ≤ r) :
    MemLp (fun x : E => ((((1 + ‖x‖ ^ 2) ^ (-r / 2) : ℝ)) : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound (C := 1) ?_ (Eventually.of_forall fun x => ?_)
  · have : (fun x : E => ((((1 + ‖x‖ ^ 2) ^ (-r / 2) : ℝ)) : ℂ)).HasTemperateGrowth := by
      fun_prop
    exact this.1.continuous.aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)

theorem pow_le_rho (x : E) (n : ℕ) : ‖x‖ ^ n ≤ (1 + ‖x‖ ^ 2) ^ ((n : ℝ) / 2) := by
  have h : ‖x‖ ^ n = (‖x‖ ^ 2) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (‖x‖) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [h]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)

theorem moments (V : 𝓢'(E, ℂ)) (hall : ∀ s, MemSobolev s 2 V)
    (v : Lp ℂ 1 (volume : Measure E)) (hv : 𝓕 V = v) (n : ℕ) :
    Integrable (fun x => ‖x‖ ^ n * ‖v x‖) volume := by
  have hd : (Module.finrank ℝ E : ℝ) < 2 * (Module.finrank ℝ E + 1) := by linarith
  have hs : MemSobolev (Module.finrank ℝ E + 1) 2 (besselPotential E ℂ n V) := by
    rw [memSobolev_besselPotential_iff]; exact hall _
  obtain ⟨w, hw⟩ := hs.fourier_memL1 hd
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hv] at hw
  have hρ := rho_memLp (E := E) n (Nat.cast_nonneg n)
  have h2 : (v : 𝓢'(E, ℂ)) = ((hρ.toLp _ • w : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_smul_eq (by fun_prop), ← hw,
      smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop), rho_mul]
    simp
  have h3 : v = (hρ.toLp _ • w : Lp ℂ 1 (volume : Measure E)) := by
    have hk := (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure E))
      (p := 1))
    rw [LinearMap.ker_eq_bot'] at hk
    have := hk (v - (hρ.toLp _ • w : Lp ℂ 1 (volume : Measure E))) (by
      simp only [ContinuousLinearMap.coe_coe, map_sub, Lp.toTemperedDistributionCLM_apply]
      rw [h2, sub_self])
    exact sub_eq_zero.mp this
  have hae : ∀ᵐ x ∂volume, v x = (((1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * w x := by
    rw [h3]
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (hρ.toLp _) w, hρ.coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  refine Integrable.mono' (L1.integrable_coeFn w).norm ?_ ?_
  · exact (continuous_norm.pow n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v).norm
  · filter_upwards [hae] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp := pow_le_rho x n
    have hq : (1 + ‖x‖ ^ 2) ^ ((n : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp [neg_div]
    have hpos : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) := by positivity
    calc ‖x‖ ^ n * ((1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * ‖w x‖)
        ≤ (1 + ‖x‖ ^ 2) ^ ((n : ℝ) / 2) * ((1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * ‖w x‖) := by
          gcongr
      _ = ‖w x‖ := by rw [← mul_assoc, hq, one_mul]

theorem smooth_rep (V : 𝓢'(E, ℂ)) (hall : ∀ s, MemSobolev s 2 V) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ ∀ g : 𝓢(E, ℂ), V g = ∫ x, g x • f x := by
  have hd : (Module.finrank ℝ E : ℝ) < 2 * (Module.finrank ℝ E + 1) := by linarith
  obtain ⟨v, hv⟩ := (hall (Module.finrank ℝ E + 1)).fourier_memL1 hd
  refine ⟨𝓕⁻ (v : E → ℂ), ?_, ?_⟩
  · rw [Real.fourierInv_eq_fourier_comp_neg]
    refine Real.contDiff_fourier (N := ⊤) (fun n _ => ?_)
    have := (moments V hall v hv n).comp_neg
    simpa using this
  · intro g
    have hflip : (-innerₗ E).flip = -innerₗ E := by
      ext x y; simp [real_inner_comm]
    have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
      (μ := (volume : Measure E)) (ν := (volume : Measure E)) (e := Real.fourierChar)
      Real.continuous_fourierChar (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; exact (continuous_fst.inner (𝕜 := ℝ) continuous_snd).neg) g.integrable
      (L1.integrable_coeFn v)
    rw [hflip] at key
    calc V g = 𝓕⁻ (𝓕 V) g := by rw [FourierTransform.fourierInv_fourier_eq]
      _ = (v : 𝓢'(E, ℂ)) (𝓕⁻ g) := by rw [fourierInv_apply, hv]
      _ = ∫ ξ, 𝓕⁻ (g : E → ℂ) ξ • v ξ := by
          rw [Lp.toTemperedDistribution_apply, SchwartzMap.fourierInv_coe]
      _ = ∫ x, g x • 𝓕⁻ (v : E → ℂ) x := key

end OMA.P_mo_511470

theorem OMA.solution : type_of% @OMA.S_mo_511470.main := by
  intro E _ _ _ _ _ Ω u U m ε hloc hm hε h0 hstep χ
  have key : ∀ n : ℕ, ∀ ψ : 𝓓(Ω, ℝ), MemSobolev (-m + n * ε) 2 (U ψ) := by
    intro n
    induction n with
    | zero => intro ψ; simpa using h0 ψ
    | succ n ih =>
      intro ψ
      have hs : -m ≤ -m + n * ε := by
        have : (0 : ℝ) ≤ n * ε := by positivity
        linarith
      obtain ⟨ψ', -, hψ'⟩ := hstep ψ (-m + n * ε) hs
      obtain ⟨z, C, hzC, hz⟩ := hψ' (ih ψ')
      have hz2 := ((besselPotential E ℂ (-m + n * ε + ε)).continuous.tendsto _).comp hz
      have hz3 : Tendsto (fun k => (z k : 𝓢'(E, ℂ))) atTop
          (𝓝 (besselPotential E ℂ (-m + n * ε + ε) (U ψ))) := by
        refine hz2.congr (fun k => ?_)
        simp only [Function.comp_apply, besselPotential_besselPotential_apply]
        rw [show -(-m + n * ε + ε) + (-m + n * ε + ε) = 0 by ring, besselPotential_zero]
        rfl
      obtain ⟨g, hg⟩ := OMA.P_mo_511470.closure_L2 z C hzC _ hz3
      have he : (-m + ((n + 1 : ℕ) : ℝ) * ε) = -m + n * ε + ε := by push_cast; ring
      rw [he]
      exact ⟨g, hg⟩
  have hall : ∀ s : ℝ, MemSobolev s 2 (U χ) := by
    intro s
    obtain ⟨n, hn⟩ := exists_nat_gt ((s + m) / ε)
    apply (key n χ).mono
    have := (div_lt_iff₀ hε).1 hn
    linarith
  obtain ⟨f, hf, hrep⟩ := OMA.P_mo_511470.smooth_rep (U χ) hall
  refine ⟨hall, f, hf, fun φ hd hc => ?_⟩
  rw [← hloc χ φ hd hc, hrep]
  congr 1
