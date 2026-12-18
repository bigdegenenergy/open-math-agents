import OMAStatements.S_mo_370684

namespace OMA.P_mo_370684

open Set MeasureTheory OMA.S_mo_370684
open scoped ENNReal NNReal

private theorem choose_center {M : Type} [MeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {U : Set M}
    (hU : MeasurableSet U) (hpos : 0 < μ U) (A : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ φ : M → ℝ,
      (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) ≤ A →
      ∃ y ∈ U, -K ≤ φ y := by
  have hfin : μ U ≠ ⊤ := measure_ne_top μ U
  have hmass : 0 < (μ U).toReal := ENNReal.toReal_pos hpos.ne' hfin
  let K : ℝ := ((A : ℝ) + 1) / (μ U).toReal
  have hK : 0 < K := div_pos (by positivity) hmass
  refine ⟨K, hK, ?_⟩
  intro φ hφ
  by_contra! h
  have hle : (∫⁻ x in U, ENNReal.ofReal K ∂μ) ≤
      ∫⁻ x in U, ENNReal.ofReal (-φ x) ∂μ :=
    setLIntegral_mono' hU fun x hx => ENNReal.ofReal_le_ofReal (by linarith [h x hx])
  have hconst : (∫⁻ x in U, ENNReal.ofReal K ∂μ) = (A : ℝ≥0∞) + 1 := by
    rw [lintegral_const, Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul hK.le, show K * (μ U).toReal = (A : ℝ) + 1 by
        exact div_mul_cancel₀ _ hmass.ne',
      ENNReal.ofReal_add A.coe_nonneg (by norm_num), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_one]
  have hbad := hle.trans ((setLIntegral_le_lintegral U _).trans hφ)
  rw [hconst] at hbad
  have hstrict : (A : ℝ≥0∞) < (A : ℝ≥0∞) + 1 := by
    exact ENNReal.lt_add_right ENNReal.coe_ne_top (by simp)
  exact hstrict.not_ge hbad

private theorem patch_bound {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {n : ℕ} (hlocal : LocalEstimate n)
    (P : ChartPatch M n μ) (A : ℝ≥0) :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0, ∀ φ : M → ℝ, Continuous φ →
      (∀ x, φ x ≤ 0) → (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) ≤ A →
      SmoothPSHOn (chartPotential P.chart P.potential φ)
        (Metric.ball P.center (5 * P.radius)) →
      (∫⁻ x in P.domain, ENNReal.ofReal (Real.exp (-a * φ x)) ∂μ) ≤ C := by
  classical
  have hopen : IsOpen P.domain := P.chart.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨K, hK, hcenter⟩ := choose_center hopen.measurableSet P.mass_pos A
  let B : ℝ := P.potential_bound
  have hr := P.radius_pos
  obtain ⟨a, ha, C, hC⟩ := hlocal (4 * P.radius) (by positivity) (K + B) B
  let D : ℝ≥0 := ⟨Real.exp (a * B), (Real.exp_pos _).le⟩
  refine ⟨a, ha, D * P.density_bound * C, ?_⟩
  intro φ hcont hnonpos hneg hpsh
  obtain ⟨y, hy, hφy⟩ := hcenter φ hneg
  let z := P.chart y
  let f := chartPotential P.chart P.potential φ
  have hy_source : y ∈ P.chart.source := hy.1
  have hz : z ∈ Metric.ball P.center P.radius := hy.2
  have hin : Metric.ball P.center P.radius ⊆ Metric.ball z ((4 * P.radius) / 2) := by
    apply Metric.ball_subset_ball'
    rw [dist_comm P.center z]
    have hd := Metric.mem_ball.mp hz
    linarith
  have hout : Metric.ball z (4 * P.radius) ⊆ Metric.ball P.center (5 * P.radius) := by
    apply Metric.ball_subset_ball'
    have hd := Metric.mem_ball.mp hz
    linarith
  have hsmall : Metric.ball P.center P.radius ⊆ Metric.ball P.center (5 * P.radius) :=
    Metric.ball_subset_ball (by linarith)
  have hvalue : ∀ x ∈ P.chart.source, f (P.chart x) = φ x + P.potential (P.chart x) := by
    intro x hx
    simp [f, chartPotential, P.chart.map_source hx, P.chart.left_inv hx]
  have hbound : ∀ w ∈ Metric.ball z (4 * P.radius), f w ≤ B := by
    intro w hw
    have hw_large := hout hw
    have hψ := (abs_le.mp (P.abs_potential_le w hw_large)).2
    have hφ := hnonpos (P.chart.symm w)
    rw [show f w = φ (P.chart.symm w) + P.potential w by
      simp [f, chartPotential, P.large_ball hw_large]]
    dsimp [B]
    linarith
  have hbelow : -(K + B) ≤ f z := by
    have hψ := (abs_le.mp (P.abs_potential_le z (hsmall hz))).1
    rw [hvalue y hy_source]
    dsimp [B]
    linarith
  have hlocal_bound := hC z f
    ⟨hpsh.1.mono hout, fun w hw => hpsh.2 w (hout hw)⟩ hbelow hbound
  have hf_meas : Measurable f := by
    exact ContinuousOn.measurable_piecewise
      ((hcont.comp_continuousOn P.chart.continuousOn_symm).add P.potential_cont)
      continuousOn_const P.chart.open_target.measurableSet
  have hcoord_meas : Measurable (chartCoord P.chart) :=
    P.chart.continuousOn.measurable_piecewise continuousOn_const P.chart.open_source.measurableSet
  let g : Coordinates n → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-a * f w))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul hf_meas).exp)
  have hg : (∫⁻ x in P.domain, g (chartCoord P.chart x) ∂μ) ≤
      (P.density_bound : ℝ≥0∞) * C := by
    rw [← lintegral_map hg_meas hcoord_meas]
    calc
      _ ≤ ∫⁻ w, g w ∂((P.density_bound : ℝ≥0∞) •
          volume.restrict (Metric.ball P.center P.radius)) := lintegral_mono' P.map_le le_rfl
      _ = (P.density_bound : ℝ≥0∞) *
          (∫⁻ w in Metric.ball P.center P.radius, g w) := lintegral_smul_measure _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((lintegral_mono_set hin).trans hlocal_bound) bot_le
  have hpoint : ∀ x ∈ P.domain, ENNReal.ofReal (Real.exp (-a * φ x)) ≤
      (D : ℝ≥0∞) * g (chartCoord P.chart x) := by
    intro x hx
    have hx_source : x ∈ P.chart.source := hx.1
    have hx_ball : P.chart x ∈ Metric.ball P.center P.radius := hx.2
    have hψ := (abs_le.mp (P.abs_potential_le _ (hsmall hx_ball))).2
    have hcoord : chartCoord P.chart x = P.chart x := by
      simp [chartCoord, hx_source]
    have hD : (D : ℝ≥0∞) = ENNReal.ofReal (Real.exp (a * B)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [hcoord, hD]
    change ENNReal.ofReal (Real.exp (-a * φ x)) ≤
      ENNReal.ofReal (Real.exp (a * B)) * ENNReal.ofReal (Real.exp (-a * f (P.chart x)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hvalue x hx_source]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    dsimp [B] at *
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hψ)]
  calc
    _ ≤ ∫⁻ x in P.domain, (D : ℝ≥0∞) * g (chartCoord P.chart x) ∂μ :=
      setLIntegral_mono' hopen.measurableSet hpoint
    _ = (D : ℝ≥0∞) * (∫⁻ x in P.domain, g (chartCoord P.chart x) ∂μ) :=
      lintegral_const_mul _ (hg_meas.comp hcoord_meas)
    _ ≤ (D : ℝ≥0∞) * ((P.density_bound : ℝ≥0∞) * C) := mul_le_mul_of_nonneg_left hg bot_le
    _ = _ := by simp [mul_assoc]

private theorem bound_at_smaller_exponent {M : Type} [MeasurableSpace M] (μ : Measure M)
    (U : Set M) (hU : MeasurableSet U) {a b : ℝ} (hab : a ≤ b)
    (φ : M → ℝ) (hφ : ∀ x, φ x ≤ 0) :
    (∫⁻ x in U, ENNReal.ofReal (Real.exp (-a * φ x)) ∂μ) ≤
    (∫⁻ x in U, ENNReal.ofReal (Real.exp (-b * φ x)) ∂μ) := by
  apply setLIntegral_mono' hU
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul, mul_neg] using mul_le_mul_of_nonneg_right hab (neg_nonneg.mpr (hφ x))

end OMA.P_mo_370684

open Set MeasureTheory OMA.S_mo_370684 OMA.P_mo_370684
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_370684.main := by
  classical
  intro n hn hlocal M _ _ _ _ μ _ ι P hcover A potentials hcont hnonpos hneg hpsh
  have hopen (j : ι) : IsOpen (P j).domain :=
    (P j).chart.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j => (P j).domain)
    hopen (by rw [hcover])
  have hfinite (t : Finset ι) :
      ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0, ∀ φ ∈ potentials,
        (∫⁻ x in ⋃ j ∈ t, (P j).domain, ENNReal.ofReal (Real.exp (-a * φ x)) ∂μ) ≤ C := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨1, by norm_num, 0, ?_⟩
      intro φ hφ
      simp
    | @insert j t hj ih =>
      obtain ⟨a, ha, Ca, hCa⟩ := patch_bound hlocal (P j) A
      obtain ⟨b, hb, Cb, hCb⟩ := ih
      refine ⟨min a b, lt_min ha hb, Ca + Cb, ?_⟩
      intro φ hφ
      have hpiece := (bound_at_smaller_exponent μ (P j).domain (hopen j).measurableSet
        (min_le_left a b) φ (hnonpos φ hφ)).trans
          (hCa φ (hcont φ hφ) (hnonpos φ hφ) (hneg φ hφ) (hpsh φ hφ j))
      have ht : IsOpen (⋃ k ∈ t, (P k).domain) :=
        isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen k
      have hrest := (bound_at_smaller_exponent μ (⋃ k ∈ t, (P k).domain) ht.measurableSet
        (min_le_right a b) φ (hnonpos φ hφ)).trans (hCb φ hφ)
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact (lintegral_union_le _ _ _).trans (by exact_mod_cast add_le_add hpiece hrest)
  obtain ⟨a, ha, C, hC⟩ := hfinite s
  have heq : (⋃ j ∈ s, (P j).domain) = univ := univ_subset_iff.mp hs
  refine ⟨a, ha, C, fun φ hφ => ?_⟩
  simpa only [heq, Measure.restrict_univ] using hC φ hφ
