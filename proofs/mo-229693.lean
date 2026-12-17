import OMAStatements.S_mo_229693

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.P_mo_229693

open OMA.S_mo_229693

private theorem truncate_tendsto {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun a : ℝ => (hf.indicator measurableSet_Ioi).toLp (truncate f a))
      atBot (𝓝 (hf.toLp f)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun a => truncate f a)
    (fun a => show MemLp (truncate f a) 2 volume from hf.indicator measurableSet_Ioi) f hf).2
  have hfin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ≠ ∞ := by
    simpa using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hf.eLpNorm_lt_top).ne
  have hlim :
      Tendsto (fun a : ℝ => ∫⁻ x, ‖truncate f a x - f x‖ₑ ^ (2 : ℝ) ∂volume)
        atBot (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure ℝ))]
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x => ‖f x‖ₑ ^ (2 : ℝ)) ?_ ?_ hfin ?_
    · exact Eventually.of_forall fun a =>
        (((hf.indicator measurableSet_Ioi).1.sub hf.1).enorm.pow_const _)
    · refine Eventually.of_forall fun a => ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Ioi a
      · simp [truncate, hx]
      · simp [truncate, hx]
    · refine ae_of_all _ fun x => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot x] with a ha
      simp [truncate, ha]
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]
  simpa [Function.comp_def] using
    (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0 |>.comp hlim

private noncomputable def kernel (x : ℝ) : ℝ := Real.sqrt x * Real.exp (-x)

private theorem kernel_memLp : MemLp kernel 2 (volume.restrict (Ioi 0)) := by
  have hcont : Continuous kernel := by unfold kernel; fun_prop
  apply (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, kernel, mul_pow, Real.sq_sqrt (le_of_lt hx), ← Real.exp_nat_mul]
  ring_nf

private theorem kernel_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt kernel ((1 - 2 * x) * Real.exp (-x) / (2 * Real.sqrt x)) x := by
  have hs := Real.sq_sqrt hx.le
  have hd : 2 * Real.sqrt x ≠ 0 := by positivity
  have hformula :
      1 / (2 * Real.sqrt x) * Real.exp (-x) + Real.sqrt x * (-Real.exp (-x)) =
        (1 - 2 * x) * Real.exp (-x) / (2 * Real.sqrt x) := by
    rw [eq_div_iff hd, add_mul]
    have hcancel : 1 / (2 * Real.sqrt x) * Real.exp (-x) * (2 * Real.sqrt x) =
        Real.exp (-x) := by field_simp
    rw [hcancel]
    linear_combination -2 * Real.exp (-x) * hs
  rw [← hformula]
  unfold kernel
  simpa [Pi.mul_def] using
    (Real.hasDerivAt_sqrt hx.ne').fun_mul ((hasDerivAt_id x).neg.exp)

private theorem kernel_deriv_not_memLp :
    ¬ MemLp (deriv kernel) 2 (volume.restrict (Ioi 0)) := by
  intro h
  have hsquare := h.integrable_sq.integrableOn (s := Ioo 0 (1 / 4))
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (fun _ hx => hx.1)] at hsquare
  let c := Real.exp (-(1 / 4 : ℝ)) / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hinv : IntegrableOn (fun x : ℝ => c ^ 2 / x) (Ioo 0 (1 / 4)) := by
    refine hsquare.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with x hx
    have hx0 : 0 < x := hx.1
    have hx4 : x < (1 : ℝ) / 4 := hx.2
    have hs := Real.sqrt_pos.2 hx0
    have he : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlower : c / Real.sqrt x ≤ deriv kernel x := by
      rw [(kernel_hasDerivAt hx0).deriv, le_div_iff₀ (by positivity)]
      calc
        c / Real.sqrt x * (2 * Real.sqrt x) = 2 * c := by field_simp
        _ = (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by dsimp [c]; ring
        _ ≤ (1 - 2 * x) * Real.exp (-x) :=
          mul_le_mul (by linarith) he (by positivity) (by linarith)
    have hnonneg : 0 ≤ c / Real.sqrt x := by positivity
    have hpow := pow_le_pow_left₀ hnonneg hlower 2
    rw [div_pow, Real.sq_sqrt hx0.le] at hpow
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0.le] using hpow
  have hinv' : IntegrableOn (fun x : ℝ => c ^ 2 / x / c ^ 2) (Ioo 0 (1 / 4)) :=
    hinv.div_const (c ^ 2)
  have hbad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 (1 / 4)) := by
    refine hinv'.congr_fun (fun x hx => ?_) measurableSet_Ioo
    simp only [Real.rpow_neg_one]
    field_simp [hc.ne', (mem_Ioo.mp hx).1.ne']
  exact (lt_irrefl (-1 : ℝ))
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 4)).1 hbad)

end OMA.P_mo_229693

open OMA.S_mo_229693 OMA.P_mo_229693

theorem OMA.solution : type_of% @OMA.S_mo_229693.main := by
  intro Ω m P _ ℱ W
  constructor
  · intro t f hf
    exact W.continuous.continuousAt.tendsto.comp (truncate_tendsto hf)
  · have hr (t : ℝ≥0) : MemLp (rateIntegrand kernel 0 t) 2 volume := by
      simp [rateIntegrand]
    refine ⟨kernel, 0, 0, 0, hr, kernel_memLp, ?_, fun _ => le_rfl,
      kernel_deriv_not_memLp, ?_, fun _ => continuous_const, martingale_zero ℝ ℱ P⟩
    · exact fun _ hx => (kernel_hasDerivAt hx).differentiableAt.differentiableWithinAt
    · intro t
      have hz : (hr t).toLp (rateIntegrand kernel 0 t) = 0 := by
        have heq : rateIntegrand kernel 0 t = (0 : ℝ → ℝ) := by
          simp [rateIntegrand, Pi.zero_def]
        exact ((hr t).toLp_congr MemLp.zero (Eventually.of_forall (congrFun heq))).trans
          MemLp.zero.toLp_zero
      change (0 : Ω → ℝ) =ᵐ[P] fun ω => (W ((hr t).toLp (rateIntegrand kernel 0 t))) ω + 0
      rw [hz, map_zero]
      simpa only [add_zero] using (Lp.coeFn_zero ℝ 2 P).symm
