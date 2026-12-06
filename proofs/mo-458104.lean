import OMAStatements.S_mo_458104

open OMA.S_mo_458104
open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv ENNReal

namespace OMA.P_mo_458104

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma sym_cont (v : E) : Continuous (symbol v) := by
  unfold symbol
  fun_prop

lemma weight_eq (v x : E) : weight v x = ENNReal.ofReal (‖symbol v x‖ ^ 2) := by
  simp [weight, ENNReal.ofReal_pow, ofReal_norm]

lemma temperate (v : E) : (freqMeasure v).HasTemperateGrowth := by
  let n := Module.finrank ℝ E + 1
  let C : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)‖ * ‖v‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (x : E) : ‖symbol v x‖ ≤ C * (1 + ‖x‖) := by
    rw [symbol, norm_mul, Complex.norm_real]
    calc
      _ ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)‖ * (‖x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (norm_nonneg _)
      _ ≤ C * (1 + ‖x‖) := by dsimp [C]; nlinarith [norm_nonneg x, norm_nonneg v, norm_nonneg (2 * (Real.pi : ℂ) * Complex.I)]
  refine ⟨⟨n + 2, ?_⟩⟩
  have hw : Measurable (weight v) := by
    unfold weight
    exact ((sym_cont v).enorm.measurable).pow_const _
  rw [freqMeasure, integrable_withDensity_iff hw (ae_of_all _ fun x => by simp [weight])]
  have hi : Integrable (fun x : E => (1 + ‖x‖) ^ (-(n : ℝ))) volume := by
    apply integrable_one_add_norm
    dsimp [n]
    push_cast
    linarith
  apply (hi.const_mul (C ^ 2)).mono'
  · have hc : Continuous (fun x : E => (1 + ‖x‖) ^ (-((↑(n + 2) : ℝ)))) :=
      (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (by
        change (1 + ‖x‖ : ℝ) ≠ 0
        positivity))
    have hc' := (hc.mul ((sym_cont v).norm.pow 2)).aestronglyMeasurable (μ := (volume : Measure E))
    convert hc' using 1
    ext x
    rw [weight_eq, ENNReal.toReal_ofReal (by positivity)]
    rfl
  · filter_upwards with x
    rw [weight_eq, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1 + ‖x‖) ^ (-((↑(n + 2) : ℝ))) * (C * (1 + ‖x‖)) ^ 2 := by gcongr; exact hb x
      _ = C ^ 2 * (1 + ‖x‖) ^ (-(n : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (1 + ‖x‖) 2]
        rw [mul_left_comm, ← Real.rpow_add (by positivity)]
        congr 2
        push_cast
        ring

lemma norm_eq (v : E) (f : 𝓢(E,ℂ)) :
    eLpNorm (𝓕 f : 𝓢(E,ℂ)) 2 (freqMeasure v) =
      eLpNorm (𝓕 (∂_{v} f) : 𝓢(E,ℂ)) 2 volume := by
  have hw : Measurable (weight v) := ((sym_cont v).enorm.measurable).pow_const _
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [freqMeasure, lintegral_withDensity_eq_lintegral_mul _ hw
    (((SchwartzMap.continuous (𝓕 f : 𝓢(E,ℂ))).enorm.measurable).pow_const _)]
  congr 1
  apply lintegral_congr
  intro x
  have h : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply h, symbol, weight]
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, enorm_mul, mul_pow]
  rfl

end OMA.P_mo_458104

open OMA.P_mo_458104

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_458104.main := by
  intro E _ _ _ _ _ v hv
  letI : (freqMeasure v).HasTemperateGrowth := temperate v
  letI : IsLocallyFiniteMeasure (freqMeasure v) := by
    change IsLocallyFiniteMeasure (volume.withDensity (weight v))
    have he : weight v = fun x => ENNReal.ofReal (‖symbol v x‖ ^ 2) := funext (weight_eq v)
    rw [he]
    exact IsLocallyFiniteMeasure.withDensity_ofReal ((sym_cont v).norm.pow 2)
  let F : 𝓢(E,ℂ) ≃L[ℂ] 𝓢(E,ℂ) := FourierTransform.fourierCLE ℂ 𝓢(E,ℂ)
  let T := (SchwartzMap.toLpCLM ℂ ℂ 2 (freqMeasure v)).toLinearMap.comp F.toLinearEquiv.toLinearMap
  refine ⟨T, ?_, ?_⟩
  · have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := freqMeasure v)
      (p := 2) ENNReal.ofNat_ne_top
    intro z
    have he : Set.range T = Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (freqMeasure v)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨F x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨F.symm x, by change (F (F.symm x)).toLp 2 _ = x.toLp 2 _; rw [F.apply_symm_apply]⟩
    rw [he]
    exact hd z
  · intro f
    refine ⟨SchwartzMap.coeFn_toLp _ _ _, ?_⟩
    change ‖(𝓕 f : 𝓢(E,ℂ)).toLp 2 (freqMeasure v)‖ₑ = _
    rw [SchwartzMap.toLp, Lp.enorm_toLp, norm_eq]
    rw [← Lp.enorm_toLp ((𝓕 (∂_{v} f) : 𝓢(E,ℂ)).memLp 2 volume),
      ← Lp.enorm_toLp ((∂_{v} f : 𝓢(E,ℂ)).memLp 2 volume)]
    change ‖(𝓕 (∂_{v} f) : 𝓢(E,ℂ)).toLp 2 volume‖ₑ = ‖(∂_{v} f : 𝓢(E,ℂ)).toLp 2 volume‖ₑ
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (SchwartzMap.norm_fourier_toL2_eq (∂_{v} f))
