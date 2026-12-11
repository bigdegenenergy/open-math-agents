import OMAStatements.S_mo_356761

open OMA.S_mo_356761
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.P_mo_356761

lemma common_bound {Y : Type} [MeasurableSpace Y] (p q v : Measure Y)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : v ≤ p) (hq : v ≤ q) {A : Set Y} (hA : MeasurableSet A) :
    |(p A).toReal - (q A).toReal| ≤ 1 - (v univ).toReal := by
  letI := isFiniteMeasure_of_le p hp
  have hpa := ENNReal.toReal_mono (measure_ne_top p A) (hp A)
  have hqa := ENNReal.toReal_mono (measure_ne_top q A) (hq A)
  have hpc := ENNReal.toReal_mono (measure_ne_top p Aᶜ) (hp Aᶜ)
  have hqc := ENNReal.toReal_mono (measure_ne_top q Aᶜ) (hq Aᶜ)
  have h1 := measureReal_add_measureReal_compl (μ := p) hA
  have h2 := measureReal_add_measureReal_compl (μ := q) hA
  have h3 := measureReal_add_measureReal_compl (μ := v) hA
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at h1 h2 h3
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma necessary (X Y : Type) [PseudoMetricSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (g : X → Measure Y) (hg : ∀ x, IsProbabilityMeasure (g x))
    (hf : HasContDensity μ g) : TVContinuous g := by
  obtain ⟨f, hm, he, hc⟩ := hf
  have hi (x : X) : ∫⁻ y, f x y ∂μ = 1 := by
    letI := hg x
    have hh := withDensity_apply (μ := μ) (f x) MeasurableSet.univ
    rw [← he x, measure_univ, Measure.restrict_univ] at hh
    exact hh.symm
  intro x ε hε
  let v (z : X) := μ.withDensity (fun y => min (f z y) (f x y))
  have hv1 (z : X) : v z ≤ g z := by
    rw [he z]
    exact withDensity_mono (ae_of_all _ fun y => min_le_left _ _)
  have hv2 (z : X) : v z ≤ g x := by
    rw [he x]
    exact withDensity_mono (ae_of_all _ fun y => min_le_right _ _)
  have ht : Tendsto (fun z => v z univ) (𝓝 x) (𝓝 1) := by
    simp only [v, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← hi x]
    apply tendsto_lintegral_filter_of_dominated_convergence (f x)
    · exact Eventually.of_forall fun z => (hm z).min (hm x)
    · exact Eventually.of_forall fun z => ae_of_all _ fun y => min_le_right _ _
    · rw [hi x]; exact ENNReal.one_ne_top
    · filter_upwards [hc] with y hy
      simpa using (hy.continuousAt.tendsto.min tendsto_const_nhds :
        Tendsto (fun z => min (f z y) (f x y)) (𝓝 x) (𝓝 (min (f x y) (f x y))))
  have hr : Tendsto (fun z => (v z univ).toReal) (𝓝 x) (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  obtain ⟨δ, hd, hδ⟩ := Metric.tendsto_nhds_nhds.mp hr ε hε
  refine ⟨δ, hd, fun z hz A hA => ?_⟩
  letI := hg z
  letI := hg x
  have hb := common_bound (g z) (g x) (v z) (hv1 z) (hv2 z) hA
  have ht' := hδ hz
  rw [Real.dist_eq] at ht'
  linarith [neg_abs_le ((v z univ).toReal - 1)]

abbrev U := Icc (0 : ℝ) 1

def J (x : U) : Set ℝ := Icc ((x : ℝ)/2) (((x : ℝ)+1)/2)

noncomputable def G (x : U) : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (J x)

lemma Jsub (x : U) : J x ⊆ Icc (0 : ℝ) 1 := by
  intro y hy
  have hx := x.property
  change (x : ℝ)/2 ≤ y ∧ y ≤ ((x : ℝ)+1)/2 at hy
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma Gprob (x : U) : IsProbabilityMeasure (G x) := by
  constructor
  rw [G, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, J, Real.volume_Icc]
  have h : ((x : ℝ)+1)/2 - (x : ℝ)/2 = 1/2 := by ring
  rw [h, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma Gtv : TVContinuous G := by
  intro x ε hε
  refine ⟨ε, hε, fun z hz A hA => ?_⟩
  letI := Gprob z
  letI := Gprob x
  let v := (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (J z ∩ J x)
  have hp : v ≤ G z := _root_.smul_le_smul_left (2 : ℝ≥0∞) (Measure.restrict_mono_set _ inter_subset_left)
  have hq : v ≤ G x := _root_.smul_le_smul_left (2 : ℝ≥0∞) (Measure.restrict_mono_set _ inter_subset_right)
  have hb := common_bound (G z) (G x) v hp hq hA
  have hv : (v univ).toReal = 1 - |(z : ℝ) - (x : ℝ)| := by
    have hx := x.property
    have hz' := z.property
    rw [show v = (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (J z ∩ J x) from rfl,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, J, J, Icc_inter_Icc,
      Real.volume_Icc, ENNReal.toReal_mul]
    norm_num
    rcases le_total (z : ℝ) (x : ℝ) with h | h
    · rw [sup_eq_right.mpr (by linarith), inf_eq_left.mpr (by linarith),
        ENNReal.toReal_ofReal (by linarith [hx.2, hz'.1]), abs_of_nonpos (by linarith)]
      ring
    · rw [sup_eq_left.mpr (by linarith), inf_eq_right.mpr (by linarith),
        ENNReal.toReal_ofReal (by linarith [hz'.2, hx.1]), abs_of_nonneg (by linarith)]
      ring
  rw [hv] at hb
  change dist (z : ℝ) (x : ℝ) < ε at hz
  rw [Real.dist_eq] at hz
  linarith

lemma Gnodensity : ¬ HasContDensity (volume.restrict (Icc (0:ℝ) 1)) G := by
  intro ⟨f, hm, he, hc⟩
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  let r (q : ℚ) : U := projIcc 0 1 zero_le_one (q : ℝ)
  have hd : DenseRange r := (projIcc_surjective (a := (0:ℝ)) (b := 1) zero_le_one).denseRange.comp
    Rat.denseRange_cast continuous_projIcc
  have hq (q : ℚ) : f (r q) =ᵐ[μ] (J (r q)).indicator (fun _ => (2:ℝ≥0∞)) := by
    have hJ : MeasurableSet (J (r q)) := measurableSet_Icc
    apply (withDensity_eq_iff_of_sigmaFinite (hm _).aemeasurable
      ((measurable_const.indicator hJ).aemeasurable)).mp
    rw [← he, withDensity_indicator hJ, withDensity_const, Measure.restrict_restrict_of_subset (Jsub _)]
    rfl
  have hg : ∀ᵐ y ∂μ, y ∉ Ioo (0:ℝ) (1/2) := by
    filter_upwards [hc, ae_all_iff.mpr hq] with y hy hfy
    intro hy'
    have hclosed : IsClosed ((fun x : U => f x y) ⁻¹' ({0, 2} : Set ℝ≥0∞)) :=
      ((Set.finite_singleton (2:ℝ≥0∞)).insert 0).isClosed.preimage hy
    have hall : ∀ x : U, f x y ∈ ({0, 2} : Set ℝ≥0∞) := by
      have hs : range r ⊆ (fun x : U => f x y) ⁻¹' ({0, 2} : Set ℝ≥0∞) := by
        rintro _ ⟨q, rfl⟩
        change f (r q) y ∈ ({0, 2} : Set ℝ≥0∞)
        rw [hfy q]
        by_cases h : y ∈ J (r q) <;> simp [Set.indicator, h]
      exact fun x => hclosed.closure_subset (closure_mono hs (hd x))
    have h0 : f (r 0) y = 2 := by
      rw [hfy 0]
      apply indicator_of_mem
      change _ ≤ y ∧ y ≤ _
      norm_num [r, projIcc_of_mem, hy'.1.le, hy'.2.le]
    have h1 : f (r 1) y = 0 := by
      rw [hfy 1]
      apply indicator_of_notMem
      intro h
      change _ ≤ y ∧ y ≤ _ at h
      norm_num [r, projIcc_of_mem] at h
      linarith [h.1, hy'.2]
    letI : PreconnectedSpace U := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨a, ha⟩ := intermediate_value_univ (r 1) (r 0) hy
      (show (1:ℝ≥0∞) ∈ Icc (f (r 1) y) (f (r 0) y) by rw [h0, h1]; norm_num)
    have := hall a
    change f a y = 1 at ha
    rw [ha] at this
    norm_num at this
  have hz : μ (Ioo (0:ℝ) (1/2)) = 0 := by
    rw [ae_iff] at hg
    simpa only [not_not, setOf_mem_eq] using hg
  rw [show μ = volume.restrict (Icc (0:ℝ) 1) from rfl,
    Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (by
      intro y hy; exact ⟨hy.1.le, by linarith [hy.2]⟩), Real.volume_Ioo] at hz
  norm_num at hz

end OMA.P_mo_356761

open OMA.P_mo_356761

theorem OMA.solution : type_of% @OMA.S_mo_356761.main := by
  refine ⟨necessary, G, Gprob, ?_, Gtv, Gnodensity⟩
  intro x
  change (2 : ℝ≥0∞) • volume.restrict (J x) ≪ _
  exact ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ (Jsub x))).smul_left _)
