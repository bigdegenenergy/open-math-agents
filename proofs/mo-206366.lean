import OMAStatements.S_mo_206366
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory
open scoped FourierTransform ENNReal
open ChristWeinstein
open OMA.S_mo_206366

namespace OMA.P_mo_206366

private def F (z : ℂ) : ℂ := 3 * z ^ 2 - 2 * z ^ 3

private lemma contDiff_F : ContDiff ℂ 1 F := by
  unfold F
  fun_prop

private lemma hasDerivAt_F (z : ℂ) : HasDerivAt F (6 * z - 6 * z ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => 3 * w ^ 2) (6 * z) z := by
    have h := (hasDerivAt_pow 2 z).const_mul 3
    have heq : (3 : ℂ) * (↑(2 : ℕ) * z ^ (2 - 1)) = 6 * z := by norm_num; ring
    rwa [heq] at h
  have h2 : HasDerivAt (fun w : ℂ => 2 * w ^ 3) (6 * z ^ 2) z := by
    have h := (hasDerivAt_pow 3 z).const_mul 2
    have heq : (2 : ℂ) * (↑(3 : ℕ) * z ^ (3 - 1)) = 6 * z ^ 2 := by norm_num; ring
    rwa [heq] at h
  exact h1.sub h2

private lemma deriv_F (z : ℂ) : deriv F z = 6 * z - 6 * z ^ 2 :=
  (hasDerivAt_F z).deriv

private noncomputable def u (x : ℝ) : ℂ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) x

private lemma measurable_u : Measurable u :=
  measurable_const.indicator measurableSet_Icc

private lemma memLp_top_u : MemLp u ∞ volume :=
  memLp_top_of_bound measurable_u.aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [u, hx]

private lemma integrable_u : Integrable u volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

private lemma memLp_two_u : MemLp u 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc 1 (Or.inr (by simp))

private lemma F_comp_u : F ∘ u = u := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp [u, F, hx]; norm_num
  · simp [u, F, hx]

private lemma deriv_F_comp_u : deriv F ∘ u = 0 := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [u, deriv_F, hx]

private lemma continuous_fourier_u : Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_u

private lemma fourier_u_zero : 𝓕 u 0 = 1 := by
  rw [Real.fourier_eq]
  have h : (fun x : ℝ => Real.fourierChar (-(inner ℝ x (0 : ℝ))) • u x) = u := by
    ext x
    simp [Real.fourierChar_apply]
  rw [h]
  change ∫ x, Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) x = 1
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  norm_num

private lemma fourier_u_norm_le_inv (ξ : ℝ) (hξ : ξ ≠ 0) :
    ‖𝓕 u ξ‖ ≤ 1 / (Real.pi * |ξ|) := by
  have hval :
      𝓕 u ξ = (Complex.exp (-(2 * Real.pi * ξ) * Complex.I) - 1) /
        (-(2 * Real.pi * ξ) * Complex.I) := by
    rw [Real.fourier_eq]
    have h1 : (fun x : ℝ => Real.fourierChar (-(inner ℝ x ξ)) • u x) =
        Set.indicator (Set.Icc (0 : ℝ) 1)
          (fun x : ℝ => Complex.exp (↑(-(2 * Real.pi * ξ) * x) * Complex.I)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [u, hx, Circle.smul_def, Real.fourierChar_apply, mul_comm, mul_left_comm, mul_assoc]
      · simp [u, hx]
    rw [h1, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    set c : ℂ := -(2 * Real.pi * ξ) * Complex.I
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero,
        or_false, false_or]
      push_neg
      exact ⟨Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hξ⟩
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * t) / c) (Complex.exp (c * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * x) * c) x :=
        hlin.cexp
      simpa [mul_div_cancel_right₀ _ hc] using hexp.div_const c
    have hcont : IntervalIntegrable (fun x : ℝ => Complex.exp (c * x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have heq : (fun x : ℝ => Complex.exp (↑(-(2 * Real.pi * ξ) * x) * Complex.I)) =
        (fun x : ℝ => Complex.exp (c * x)) := by
      ext x
      congr 1
      simp only [c]
      push_cast
      ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp [sub_div]
  rw [hval, norm_div]
  have hnum : ‖Complex.exp (-(2 * Real.pi * ξ) * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (-(2 * Real.pi * ξ) * Complex.I) - 1‖
        ≤ ‖Complex.exp (-(2 * Real.pi * ξ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          have hcast : (-(2 * Real.pi * ξ) : ℂ) = ↑(-(2 * Real.pi * ξ) : ℝ) := by
            push_cast; ring
          rw [hcast, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hden : ‖(-(2 * Real.pi * ξ) * Complex.I : ℂ)‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos]
  rw [hden]
  calc ‖Complex.exp (-(2 * Real.pi * ξ) * Complex.I) - 1‖ / (2 * Real.pi * |ξ|)
      ≤ 2 / (2 * Real.pi * |ξ|) := by gcongr
    _ = 1 / (Real.pi * |ξ|) := by ring

private lemma integrableOn_abs_rpow_Ioi {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun x : ℝ => |x| ^ a) (Set.Ioi 1) volume := by
  refine (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  simp [abs_of_pos hxpos]

private lemma integrableOn_abs_rpow_Iio {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun x : ℝ => |x| ^ a) (Set.Iio (-1)) volume := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
    ext x
    simp [lt_neg]
  have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi (1 : ℝ)) (f := fun x : ℝ => |x| ^ a)
  rw [hpre] at hmp
  have h := hmp.mpr (integrableOn_abs_rpow_Ioi ha)
  exact h.congr_fun (fun x _ => by simp) measurableSet_Iio

private lemma memLp_two_of_continuous_of_rpow_bound {f : ℝ → ℂ} (hf : Continuous f)
    {C a : ℝ} (ha : a < -1) (hbound : ∀ ξ : ℝ, 1 < |ξ| → ‖f ξ‖ ^ 2 ≤ C * |ξ| ^ a) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  have hsq_cont : Continuous (fun ξ : ℝ => ‖f ξ‖ ^ 2) := (continuous_norm.comp hf).pow 2
  have hIcc : IntegrableOn (fun ξ : ℝ => ‖f ξ‖ ^ 2) (Set.Icc (-1) 1) volume :=
    hsq_cont.integrableOn_Icc
  have hIoi : IntegrableOn (fun ξ : ℝ => ‖f ξ‖ ^ 2) (Set.Ioi 1) volume := by
    refine ((integrableOn_abs_rpow_Ioi ha).const_mul C).mono'
      hsq_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hgt : 1 < |ξ| := by
      have : 0 < ξ := lt_trans zero_lt_one hξ
      simpa [abs_of_pos this] using hξ
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hbound ξ hgt
  have hIio : IntegrableOn (fun ξ : ℝ => ‖f ξ‖ ^ 2) (Set.Iio (-1)) volume := by
    refine ((integrableOn_abs_rpow_Iio ha).const_mul C).mono'
      hsq_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with ξ hξ
    have hgt : 1 < |ξ| := by
      have hneg : ξ < 0 := lt_trans hξ (by norm_num)
      rw [abs_of_neg hneg]
      linarith [Set.mem_Iio.mp hξ]
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hbound ξ hgt
  have huniv : (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi 1) ∪ Set.Iio (-1) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h | h
    · exact Or.inr h
    · rcases le_or_gt x 1 with h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr h')
  rw [← integrableOn_univ, ← huniv]
  exact (hIcc.union hIoi).union hIio

private lemma memLp_two_fourier_u : MemLp (𝓕 u) 2 volume := by
  refine memLp_two_of_continuous_of_rpow_bound continuous_fourier_u
    (C := (Real.pi ^ 2)⁻¹) (a := -2) (by norm_num) ?_
  intro ξ hξ
  have hne : ξ ≠ 0 := by
    intro h0
    simp [h0] at hξ
    norm_num at hξ
  have hpos : 0 < |ξ| := abs_pos.mpr hne
  have h1 := fourier_u_norm_le_inv ξ hne
  calc ‖𝓕 u ξ‖ ^ 2
      ≤ (1 / (Real.pi * |ξ|)) ^ 2 := by gcongr
    _ = (Real.pi ^ 2)⁻¹ * (|ξ| ^ (2 : ℝ))⁻¹ := by
        rw [Real.rpow_two]
        ring
    _ = (Real.pi ^ 2)⁻¹ * |ξ| ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hpos.le]

private noncomputable def g (ξ : ℝ) : ℂ :=
  (↑((2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ)) : ℂ) * 𝓕 u ξ

private lemma continuous_g : Continuous g := by
  unfold g
  refine Continuous.mul ?_ continuous_fourier_u
  refine Complex.continuous_ofReal.comp ?_
  exact (continuous_const.mul continuous_abs).rpow_const (fun _ => Or.inr (by norm_num))

private lemma memLp_two_g : MemLp g 2 volume := by
  refine memLp_two_of_continuous_of_rpow_bound continuous_g
    (C := (2 * Real.pi) ^ (1 / 2 : ℝ) / Real.pi ^ 2) (a := -3 / 2) (by norm_num) ?_
  intro ξ hξ
  have hne : ξ ≠ 0 := by
    intro h0
    simp [h0] at hξ
    norm_num at hξ
  have hpos : 0 < |ξ| := abs_pos.mpr hne
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := fourier_u_norm_le_inv ξ hne
  have hnorm : ‖g ξ‖ = (2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ) * ‖𝓕 u ξ‖ := by
    simp only [g, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [hnorm, mul_pow]
  have hpow : ((2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ)) ^ 2 = (2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow, Real.mul_rpow (by positivity) hpos.le]
  calc (2 * Real.pi) ^ (1 / 2 : ℝ) * |ξ| ^ (1 / 2 : ℝ) * ‖𝓕 u ξ‖ ^ 2
      ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * |ξ| ^ (1 / 2 : ℝ) * (1 / (Real.pi * |ξ|)) ^ 2 := by
        gcongr
    _ = ((2 * Real.pi) ^ (1 / 2 : ℝ) / Real.pi ^ 2) * (|ξ| ^ (1 / 2 : ℝ) * |ξ| ^ (-2 : ℝ)) := by
        rw [Real.rpow_neg hpos.le, Real.rpow_two]
        ring
    _ = ((2 * Real.pi) ^ (1 / 2 : ℝ) / Real.pi ^ 2) * |ξ| ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add hpos]
        norm_num

private lemma fourier_toLp_u_eq :
    (𝓕 (memLp_two_u.toLp u) : Lp (α := ℝ) ℂ 2 volume) = memLp_two_fourier_u.toLp (𝓕 u) := by
  have hsub : Lp.toTemperedDistributionCLM ℂ volume 2
      ((𝓕 (memLp_two_u.toLp u) : Lp (α := ℝ) ℂ 2 volume) - memLp_two_fourier_u.toLp (𝓕 u)) = 0 := by
    rw [map_sub, sub_eq_zero]
    ext φ
    simp only [Lp.toTemperedDistributionCLM_apply]
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    have hL : ∫ x, (𝓕 φ) x • (memLp_two_u.toLp u) x = ∫ x, (𝓕 φ) x • u x := by
      apply integral_congr_ae
      filter_upwards [memLp_two_u.coeFn_toLp] with x hx
      rw [hx]
    have hR : ∫ x, φ x • (memLp_two_fourier_u.toLp (𝓕 u)) x = ∫ x, φ x • (𝓕 u) x := by
      apply integral_congr_ae
      filter_upwards [memLp_two_fourier_u.coeFn_toLp] with x hx
      rw [hx]
    rw [hL, hR]
    have hself := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := volume) (ν := volume) (L := LinearMap.mul ℝ ℝ)
      Real.continuous_fourierChar continuous_mul φ.integrable integrable_u
    simpa [Real.fourier_eq, SchwartzMap.fourier_coe, VectorFourier.fourierIntegral,
      LinearMap.mul_apply', mul_comm] using hself
  have hker : (𝓕 (memLp_two_u.toLp u) : Lp (α := ℝ) ℂ 2 volume) -
      memLp_two_fourier_u.toLp (𝓕 u) ∈ (Lp.toTemperedDistributionCLM ℂ volume 2).ker := hsub
  rw [Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot, sub_eq_zero] at hker
  exact hker

end OMA.P_mo_206366

theorem OMA.solution : type_of% @OMA.S_mo_206366.main := by
  refine ⟨1 / 4, 4, 2, 4 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  let duLp : Lp (α := ℝ) ℂ 2 volume := 𝓕⁻ (OMA.P_mo_206366.memLp_two_g.toLp OMA.P_mo_206366.g)
  let du : ℝ → ℂ := duLp
  have hdu_memLp : MemLp du 2 volume := Lp.memLp duLp
  have hdu_toLp : hdu_memLp.toLp du = duLp := Lp.toLp_coeFn duLp hdu_memLp
  have hfrac_u : HasFractionalDerivative (1 / 4) OMA.P_mo_206366.u du := by
    refine ⟨OMA.P_mo_206366.memLp_two_u, hdu_memLp, ?_⟩
    unfold IsFractionalDerivative
    rw [hdu_toLp, show 𝓕 duLp = OMA.P_mo_206366.memLp_two_g.toLp OMA.P_mo_206366.g from
      FourierTransform.fourier_fourierInv_eq _]
    have h1 := OMA.P_mo_206366.memLp_two_g.coeFn_toLp
    have h2 : (𝓕 (OMA.P_mo_206366.memLp_two_u.toLp OMA.P_mo_206366.u) : Lp (α := ℝ) ℂ 2 volume)
        =ᵐ[volume] 𝓕 OMA.P_mo_206366.u := by
      rw [OMA.P_mo_206366.fourier_toLp_u_eq]
      exact OMA.P_mo_206366.memLp_two_fourier_u.coeFn_toLp
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
    rfl
  refine ⟨OMA.P_mo_206366.F, OMA.P_mo_206366.u, du, du, OMA.P_mo_206366.contDiff_F,
    by simp [OMA.P_mo_206366.F], OMA.P_mo_206366.memLp_top_u, ?_, ?_, hfrac_u, ?_, ?_⟩
  · rw [OMA.P_mo_206366.deriv_F_comp_u]
    exact MemLp.zero
  · simpa using hdu_memLp
  · rw [OMA.P_mo_206366.F_comp_u]
    exact hfrac_u
  · intro C hle
    rw [OMA.P_mo_206366.deriv_F_comp_u, eLpNorm_zero, mul_zero, zero_mul, nonpos_iff_eq_zero] at hle
    have hrne : ENNReal.ofReal (4 / 3 : ℝ) ≠ 0 := by norm_num
    have hdu_zero : du =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hdu_memLp.aestronglyMeasurable hrne).mp hle
    have hduLp_zero : duLp = 0 := (Lp.eq_zero_iff_ae_eq_zero).mpr hdu_zero
    have hg_toLp_zero : OMA.P_mo_206366.memLp_two_g.toLp OMA.P_mo_206366.g = 0 := by
      have h := congrArg (𝓕 : Lp (α := ℝ) ℂ 2 volume → Lp (α := ℝ) ℂ 2 volume) hduLp_zero
      have h0 : (𝓕 (0 : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume) = 0 :=
        map_zero (Lp.fourierTransformₗᵢ ℝ ℂ)
      simpa only [duLp, FourierTransform.fourier_fourierInv_eq, h0] using h
    have hg_zero : OMA.P_mo_206366.g =ᵐ[volume] 0 :=
      OMA.P_mo_206366.memLp_two_g.coeFn_toLp.symm.trans
        ((Lp.eq_zero_iff_ae_eq_zero).mp hg_toLp_zero)
    have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simp
    have hFu_zero : 𝓕 OMA.P_mo_206366.u =ᵐ[volume] 0 := by
      filter_upwards [hg_zero, hne0] with ξ hξg hξ0
      simp only [Pi.zero_apply, OMA.P_mo_206366.g, mul_eq_zero, Complex.ofReal_eq_zero] at hξg
      have hpos : 0 < (2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hξ0)) _
      exact hξg.resolve_left hpos.ne'
    have hFu_eq_zero : 𝓕 OMA.P_mo_206366.u = 0 :=
      (OMA.P_mo_206366.continuous_fourier_u.ae_eq_iff_eq volume continuous_const).mp hFu_zero
    have h0 : 𝓕 OMA.P_mo_206366.u 0 = 0 := congrFun hFu_eq_zero 0
    rw [OMA.P_mo_206366.fourier_u_zero] at h0
    exact one_ne_zero h0
