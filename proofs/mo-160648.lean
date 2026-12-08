import OMAStatements.S_mo_160648

open OMA.S_mo_160648
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro α p hp hp' μ hprob hx hs
  letI : IsProbabilityMeasure μ := hprob
  let g : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) (α * x)
  let f : ℝ → ℝ := fun x => x - g x
  let k : ℝ → ℝ := fun x => f x + 1
  change μ = ENNReal.ofReal (1-p) • μ.map f + ENNReal.ofReal p • μ.map k at hs
  change (∫ x, g x ∂μ) = p
  have mg : Measurable g :=
    (monotone_cdf (gaussianReal 0 1)).measurable.comp (measurable_const.mul measurable_id)
  have mf : Measurable f := measurable_id.sub mg
  have mk : Measurable k := mf.add measurable_const
  have hg : Integrable g μ := by
    apply (integrable_const (1 : ℝ)).mono_nonneg mg.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => cdf_nonneg _ _
    · exact Filter.Eventually.of_forall fun x => cdf_le_one _ _
  have hf : Integrable f μ := hx.sub hg
  have hk : Integrable k μ := hf.add (integrable_const 1)
  have hfmap : Integrable (fun x : ℝ => x) (μ.map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable mf.aemeasurable).2 hf
  have hkmap : Integrable (fun x : ℝ => x) (μ.map k) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable mk.aemeasurable).2 hk
  have he := congrArg (fun ν : Measure ℝ => ∫ x : ℝ, x ∂ν) hs
  change (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂(ENNReal.ofReal (1-p) • μ.map f + ENNReal.ofReal p • μ.map k) at he
  rw [integral_add_measure (hfmap.smul_measure ENNReal.ofReal_ne_top)
    (hkmap.smul_measure ENNReal.ofReal_ne_top)] at he
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hp'),
    ENNReal.toReal_ofReal hp, integral_map mf.aemeasurable hfmap.aestronglyMeasurable,
    integral_map mk.aemeasurable hkmap.aestronglyMeasurable] at he
  change (∫ x : ℝ, x ∂μ) = (1-p) * (∫ x, f x ∂μ) + p * (∫ x, k x ∂μ) at he
  have hfi : (∫ x, f x ∂μ) = (∫ x : ℝ, x ∂μ) - (∫ x, g x ∂μ) :=
    integral_sub hx hg
  have hki : (∫ x, k x ∂μ) = (∫ x, f x ∂μ) + 1 := by
    change (∫ x, f x + (1 : ℝ) ∂μ) = _
    rw [integral_add hf (integrable_const 1), integral_const]
    simp
  rw [hki, hfi] at he
  nlinarith
