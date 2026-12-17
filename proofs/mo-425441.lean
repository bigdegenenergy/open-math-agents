import OMAStatements.S_mo_425441

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Interval

namespace OMA.P_mo_425441

open OMA.S_mo_425441 Classical

noncomputable def coordinate : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

noncomputable def line : ℝ ≃ₗᵢ[ℝ] Space 1 := coordinate.symm

lemma line_coord (x : ℝ) : line x 0 = x :=
  coordinate.apply_symm_apply x

lemma line_one : line 1 = PiLp.single 2 (0 : Fin 1) 1 := by
  apply coordinate.injective
  change line 1 0 = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  simp [line_coord]

noncomputable def window : Set ℝ := Icc (-(1 / 4)) (1 / 4)

noncomputable def fReal : ℝ → ℝ := window.indicator (fun _ => 1)

noncomputable def gReal : ℝ → ℝ := (Icc 0 1).indicator (fun _ => 1)

noncomputable def testF (x : Space 1) : ℝ := fReal (coordinate x)

noncomputable def testG (x : Space 1) : Space 1 := line (gReal (coordinate x))

lemma memLp_testF : MemLp testF ∞ volume := by
  refine memLp_top_of_bound ?_ 1 (ae_of_all _ fun x => ?_)
  · exact ((measurable_const.indicator (measurableSet_Icc : MeasurableSet window)).comp
      coordinate.measurePreserving.measurable).aestronglyMeasurable
  · unfold testF fReal
    by_cases h : coordinate x ∈ window <;> simp [h]

lemma compact_testF : HasCompactSupport testF := by
  refine HasCompactSupport.intro (K := coordinate ⁻¹' window) ?_ (fun x hx => ?_)
  · exact coordinate.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc :
      IsCompact window)
  · exact indicator_of_notMem (show coordinate x ∉ window from hx) (fun _ : ℝ => (1 : ℝ))

lemma integrable_testG : Integrable testG := by
  have h : Integrable (fun x : ℝ => line (gReal x)) := by
    have heq : (fun x : ℝ => line (gReal x)) =
        (Icc (0 : ℝ) 1).indicator (fun _ => line 1) := by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [gReal, hx]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact coordinate.measurePreserving.integrable_comp_of_integrable h

lemma derivative_along_line (φ : Space 1 → ℝ)
    (hφ : Differentiable ℝ φ) (t : ℝ) :
    deriv (fun s => φ (line s)) t =
      fderiv ℝ φ (line t) (PiLp.single 2 (0 : Fin 1) 1) := by
  rw [← line_one]
  exact (((hφ (line t)).hasFDerivAt.comp t
    line.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).hasDerivAt).deriv

lemma testG_variation : totalVariation testG ≤ ENNReal.ofReal 2 := by
  refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
  let ψ : ℝ → ℝ := fun t => φ.val 0 0 (line t)
  have hψ : ContDiff ℝ 1 ψ :=
    ((φ.property.1 0 0).1.of_le (by simp)).comp
      line.toContinuousLinearEquiv.contDiff
  have hbound (t : ℝ) : |ψ t| ≤ 1 := by
    have ht := φ.property.2 (line t)
    simp only [Fin.sum_univ_one] at ht
    have hsq : |ψ t| ^ 2 ≤ 1 := by simpa only [sq_abs, ψ] using ht
    nlinarith [abs_nonneg (ψ t)]
  have hpair :
      (∫ x, ∑ i, testG x i * ∑ j, fderiv ℝ (φ.val i j) x (PiLp.single 2 j 1)) =
        ∫ t, gReal t * deriv ψ t := by
    rw [← line.measurePreserving.integral_comp' (f := line.toMeasurableEquiv)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [Fin.sum_univ_one]
    change testG (line t) 0 * fderiv ℝ (φ.val 0 0) (line t) (PiLp.single 2 0 1) =
      gReal t * deriv ψ t
    have hval : testG (line t) 0 = gReal t := by
      change line (gReal (coordinate (line t))) 0 = gReal t
      rw [line_coord]
      rw [show coordinate (line t) = t from coordinate.apply_symm_apply t]
    rw [hval]
    have hd := derivative_along_line (φ.val 0 0)
      ((φ.property.1 0 0).1.differentiable (by simp)) t
    exact congrArg (gReal t * ·) hd.symm
  rw [hpair]
  have hcut : (fun t => gReal t * deriv ψ t) =
      (Icc (0 : ℝ) 1).indicator (deriv ψ) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [gReal, ht]
  rw [hcut, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hψ.differentiable (by norm_num) t)
      ((hψ.continuous_deriv (by norm_num)).intervalIntegrable 0 1)]
  linarith [(abs_le.mp (hbound 0)).1, (abs_le.mp (hbound 1)).2]

lemma testG_bv : IsBV testG :=
  ⟨integrable_testG, testG_variation.trans_lt ENNReal.ofReal_lt_top⟩

noncomputable def kernelReal (ε x y : ℝ) : ℝ :=
  if x ∈ window ∧ y ∈ window ∧ (0 ≤ x ∧ y < 0 ∨ 0 ≤ y ∧ x < 0) ∧
      (ε ≤ |x - y| ∧ |x - y| ≤ 1 / 2) then
    1 / |x - y| ^ 2
  else 0

lemma kernel_line (ε x y : ℝ) :
    kernel testF testG ε (line x) (line y) = kernelReal ε x y := by
  have hf (t : ℝ) : testF (line t) = fReal t := by simp [testF, line]
  have hg (t : ℝ) : testG (line t) = line (gReal t) := by simp [testG, line]
  have hdist : ‖line x - line y‖ = |x - y| := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have hinner : ⟪testG (line x) - testG (line y), line x - line y⟫_ℝ =
      (gReal x - gReal y) * (x - y) := by
    simp only [hg, ← map_sub, line.inner_map_map, Real.inner_apply]
  unfold kernel kernelReal
  rw [hf, hf, hinner, hdist]
  change (if ε ≤ |x - y| ∧ |x - y| ≤ 1 / 2 then
    fReal x * fReal y * ((gReal x - gReal y) * (x - y)) / |x - y| ^ 3
    else 0) = _
  by_cases he : ε ≤ |x - y| ∧ |x - y| ≤ 1 / 2
  swap
  · rw [if_neg he, if_neg (fun h => he h.2.2.2)]
  rw [if_pos he]
  simp only [he, and_true]
  by_cases hx : x ∈ window
  swap
  · simp [hx, fReal]
  by_cases hy : y ∈ window
  swap
  · simp [hy, fReal]
  have hx1 : x ≤ 1 := by have := hx.2; linarith
  have hy1 : y ≤ 1 := by have := hy.2; linarith
  by_cases hxp : 0 ≤ x <;> by_cases hyp : 0 ≤ y
  · simp [hx, hy, fReal, gReal, hxp, hyp, hx1, hy1, not_lt.mpr]
  · have hyn : y < 0 := lt_of_not_ge hyp
    have hxy : 0 < x - y := by linarith
    simp [hx, hy, fReal, gReal, hxp, hyp, hx1, hyn, abs_of_pos hxy]
    field_simp
  · have hxn : x < 0 := lt_of_not_ge hxp
    have hxy : x - y < 0 := by linarith
    simp [hx, hy, fReal, gReal, hxp, hyp, hy1, hxn, abs_of_neg hxy]
    field_simp
  · simp [hx, hy, fReal, gReal, hxp, hyp]

lemma truncatedIntegral_line (ε : ℝ) :
    truncatedIntegral testF testG ε = ∫ x, ∫ y, kernelReal ε x y := by
  unfold truncatedIntegral
  rw [← line.measurePreserving.integral_comp' (f := line.toMeasurableEquiv)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∫ y, kernel testF testG ε (line x) y) = _
  rw [← line.measurePreserving.integral_comp' (f := line.toMeasurableEquiv)]
  exact integral_congr_ae (ae_of_all _ (kernel_line ε x))

lemma measurable_kernelReal {α : Type*} [MeasurableSpace α] (ε : ℝ)
    {x y : α → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun t => kernelReal ε (x t) (y t)) := by
  refine Measurable.ite ?_ (measurable_const.div ((hx.sub hy).abs.pow_const 2))
    measurable_const
  have hsign : MeasurableSet {t | 0 ≤ x t ∧ y t < 0 ∨ 0 ≤ y t ∧ x t < 0} :=
    ((measurableSet_le measurable_const hx).inter (measurableSet_lt hy measurable_const)).union
      ((measurableSet_le measurable_const hy).inter (measurableSet_lt hx measurable_const))
  have hdist : MeasurableSet {t | ε ≤ |x t - y t| ∧ |x t - y t| ≤ 1 / 2} :=
    (measurableSet_le measurable_const (hx.sub hy).abs).inter
      (measurableSet_le (hx.sub hy).abs measurable_const)
  exact (measurableSet_Icc.preimage hx).inter
    ((measurableSet_Icc.preimage hy).inter (hsign.inter hdist))

lemma kernelReal_nonneg (ε x y : ℝ) : 0 ≤ kernelReal ε x y := by
  unfold kernelReal
  split_ifs <;> positivity

lemma kernelReal_bound {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ‖kernelReal ε x y‖ ≤ 1 / ε ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernelReal_nonneg ε x y)]
  unfold kernelReal
  split_ifs with h
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hε.le h.2.2.2.1 2)
  · positivity

lemma integrable_kernelReal_left {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (kernelReal ε x) := by
  have hi : Integrable (window.indicator (fun _ => 1 / ε ^ 2)) volume := by
    exact (integrable_indicator_iff (s := window) measurableSet_Icc).2
      (integrableOn_const (isCompact_Icc : IsCompact window).measure_lt_top.ne)
  refine hi.mono' (measurable_kernelReal ε measurable_const measurable_id).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ window
  · rw [indicator_of_mem hy]
    exact kernelReal_bound hε _ _
  · simp [kernelReal, hy]

lemma integrable_kernelReal_prod {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ => kernelReal ε p.1 p.2) (volume.prod volume) := by
  have hs : MeasurableSet (window ×ˢ window) := measurableSet_Icc.prod measurableSet_Icc
  have hi : Integrable ((window ×ˢ window).indicator (fun _ => 1 / ε ^ 2))
      (volume.prod volume) := by
    rw [integrable_indicator_iff hs]
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine hi.mono' (measurable_kernelReal ε measurable_fst measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  by_cases h : p ∈ window ×ˢ window
  · rw [indicator_of_mem h]
    exact kernelReal_bound hε _ _
  · rw [indicator_of_notMem h]
    simp only [mem_prod, not_and_or] at h
    rcases h with hx | hy
    · simp [kernelReal, hx]
    · simp [kernelReal, hy]

lemma integral_kernelReal_lower {ε x : ℝ} (hε : 0 < ε) (hx₀ : ε ≤ x)
    (hx₁ : x ≤ 1 / 4) :
    (1 / 4) * x⁻¹ ≤ ∫ y, kernelReal ε x y := by
  have hx : 0 < x := hε.trans_le hx₀
  let r : ℝ := 1 / (4 * x ^ 2)
  have hs : Integrable (fun y => r) (volume.restrict (Ico (-x) 0)) :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hpoint (y : ℝ) (hy : y ∈ Ico (-x) 0) : r ≤ kernelReal ε x y := by
    have hyneg := hy.2
    have hylo := hy.1
    have hxwin : x ∈ window := ⟨by linarith, hx₁⟩
    have hywin : y ∈ window := ⟨by linarith, by linarith⟩
    have hxy : 0 < x - y := by linarith
    have htrunc : ε ≤ |x - y| ∧ |x - y| ≤ 1 / 2 := by
      rw [abs_of_pos hxy]
      constructor <;> linarith
    unfold kernelReal
    rw [if_pos ⟨hxwin, hywin, Or.inl ⟨hx.le, hyneg⟩, htrunc⟩, abs_of_pos hxy]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hle : x - y ≤ 2 * x := by linarith
    have := pow_le_pow_left₀ hxy.le hle 2
    nlinarith
  calc
    (1 / 4) * x⁻¹ = ∫ _ in Ico (-x) 0, r := by
      rw [setIntegral_const]
      simp only [Measure.real, Real.volume_Ico, zero_sub, neg_neg,
        ENNReal.toReal_ofReal hx.le, smul_eq_mul, r]
      field_simp
    _ ≤ ∫ y in Ico (-x) 0, kernelReal ε x y :=
      setIntegral_mono_on hs (integrable_kernelReal_left hε x).integrableOn
        measurableSet_Ico hpoint
    _ ≤ ∫ y, kernelReal ε x y :=
      setIntegral_le_integral (integrable_kernelReal_left hε x)
        (Eventually.of_forall (kernelReal_nonneg ε x))

lemma log_lower {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1 / 4) :
    (1 / 4) * Real.log ((1 / 4) / ε) ≤ truncatedIntegral testF testG ε := by
  rw [truncatedIntegral_line]
  have houter := (integrable_kernelReal_prod hε).integral_prod_left
  have hcont : ContinuousOn (fun x : ℝ => (1 / 4) * x⁻¹) (Icc ε (1 / 4)) := by
    apply continuousOn_const.mul
    exact continuousOn_inv₀.mono (fun x hx => by simpa using (hε.trans_le hx.1).ne')
  calc
    (1 / 4) * Real.log ((1 / 4) / ε) = ∫ x in Icc ε (1 / 4), (1 / 4) * x⁻¹ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hε (by norm_num)]
    _ ≤ ∫ x in Icc ε (1 / 4), ∫ y, kernelReal ε x y :=
      setIntegral_mono_on hcont.integrableOn_Icc houter.integrableOn measurableSet_Icc
        (fun x hx => integral_kernelReal_lower hε hx.1 hx.2)
    _ ≤ ∫ x, ∫ y, kernelReal ε x y :=
      setIntegral_le_integral houter (ae_of_all _ fun x =>
        integral_nonneg (kernelReal_nonneg ε x))

end OMA.P_mo_425441

open OMA.P_mo_425441
open OMA.S_mo_425441

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425441.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 1 (by omega) testF memLp_testF compact_testF
  let ε : ℝ := (1 / 4) / Real.exp (8 * C + 4)
  have hε : 0 < ε := by positivity
  have hexp : 1 ≤ Real.exp (8 * C + 4) :=
    Real.one_le_exp (by linarith)
  have hle : ε ≤ 1 / 4 := div_le_self (by norm_num) hexp
  have heq : (1 / 4 : ℝ) / ε = Real.exp (8 * C + 4) := by
    dsimp [ε]
    field_simp [Real.exp_ne_zero]
  have hlo := log_lower hε hle
  rw [heq, Real.log_exp] at hlo
  have hhi := hbound ε hε testG testG_bv
  have hv : (totalVariation testG).toReal ≤ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) testG_variation
  linarith [mul_le_mul_of_nonneg_left hv hC]
