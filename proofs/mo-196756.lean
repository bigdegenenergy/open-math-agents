import OMAStatements.S_mo_196756

-- Credit @bigdegenenergy.
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open OMA.S_mo_196756

theorem OMA.solution : type_of% @OMA.S_mo_196756.main := by
  intro E _ _ _ _ _ _ m _ p hp _ t ht Ω _ P _ X hX hInd
  have hw : Continuous wave := by
    unfold wave
    exact (Complex.continuous_ofReal.mul continuous_const).cexp
  have hlim : ∀ i, ∀ᵐ ω ∂P, Tendsto (observed (fun j => X i j ω)) atTop
      (𝓝 (charFun (m.withDensity p) (t i))) := by
    intro i
    have hid : ∀ j, IdentDistrib (wave ∘ X i j) (wave ∘ X i 0) P P := by
      intro j
      exact ((hX i j).trans (hX i 0).symm).comp hw.measurable
    have hind : Pairwise (fun j k => IndepFun (wave ∘ X i j) (wave ∘ X i k) P) := by
      intro j k hjk
      exact (hInd i j k hjk).comp hw.measurable hw.measurable
    have hint : Integrable (wave ∘ X i 0) P := by
      apply Integrable.of_bound ((hw.measurable.comp_aemeasurable (hX i 0).aemeasurable_fst).aestronglyMeasurable) 1
      filter_upwards with ω
      simp [wave, Complex.norm_exp_ofReal_mul_I]
    have heq : (∫ ω, (wave ∘ X i 0) ω ∂P) = charFun (m.withDensity p) (t i) := by
      rw [((hX i 0).comp hw.measurable).integral_eq]
      simp [charFun_apply, wave, InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
    have hs := strong_law_ae (fun j => wave ∘ X i j) hint hind hid
    rw [heq] at hs
    exact hs
  filter_upwards [ae_all_iff.mpr hlim] with ω hω
  intro q hq _
  constructor
  · intro h
    apply (withDensity_eq_iff_of_sigmaFinite hp hq).mp
    apply Measure.ext_of_charFun
    apply ht.equalizer continuous_charFun continuous_charFun
    funext i
    exact tendsto_nhds_unique (hω i) (h i)
  · intro heq
    have hm : m.withDensity p = m.withDensity q :=
      (withDensity_eq_iff_of_sigmaFinite hp hq).mpr heq
    simpa [← hm] using hω
