import OMAStatements.S_mo_339271

open OMA.S_mo_339271
open MeasureTheory ProbabilityTheory Filter Set Polynomial
open scoped unitInterval Topology BigOperators NNReal

namespace OMA.P_mo_339271

section Helpers

universe u

lemma ae_nonneg_of_iid_sum_lognormal
    {m : ℝ} {v : ℝ≥0} {k : ℕ} (hk : 2 ≤ k)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → ℝ} {i : Fin k}
    (hXindep : iIndepFun X P)
    (hXident : ∀ j, IdentDistrib (X j) (X i) P P)
    (hsum : IdentDistrib (fun ω => ∑ j, X j ω) Real.exp P (gaussianReal m v)) :
    ∀ᵐ ω ∂P, 0 ≤ X i ω := by
  have hmeas_inter : P (⋂ j : Fin k, (X j)⁻¹' Iio 0) = ∏ j : Fin k, P ((X j)⁻¹' Iio 0) :=
    hXindep.meas_iInter fun j => ⟨Iio 0, measurableSet_Iio, rfl⟩
  have hident_meas : ∀ j : Fin k, P ((X j)⁻¹' Iio 0) = P ((X i)⁻¹' Iio 0) :=
    fun j => (hXident j).measure_mem_eq measurableSet_Iio
  have hprod_eq : P (⋂ j : Fin k, (X j)⁻¹' Iio 0) = P ((X i)⁻¹' Iio 0) ^ k := by
    rw [hmeas_inter]
    simp [hident_meas]
  have hsub : (⋂ j : Fin k, (X j)⁻¹' Iio 0) ⊆ (fun ω => ∑ j, X j ω)⁻¹' Iio 0 := by
    intro ω hω
    simp only [mem_iInter, mem_preimage, mem_Iio] at hω ⊢
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hlt : ∑ j : Fin k, X j ω < ∑ _j : Fin k, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ => hω j
    simpa using hlt
  have hsum_zero : P ((fun ω => ∑ j, X j ω)⁻¹' Iio 0) = 0 := by
    rw [hsum.measure_mem_eq measurableSet_Iio]
    have hempty : Real.exp⁻¹' Iio 0 = ∅ := by
      ext z
      simp [not_lt.mpr (Real.exp_pos z).le]
    rw [hempty, measure_empty]
  have hpow_zero : P ((X i)⁻¹' Iio 0) ^ k = 0 := by
    rw [← hprod_eq]
    exact le_antisymm ((measure_mono hsub).trans hsum_zero.le) bot_le
  have hzero : P ((X i)⁻¹' Iio 0) = 0 :=
    eq_zero_of_pow_eq_zero hpow_zero
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp [not_le]

lemma rootMoment_eq_integral
    {m : ℝ} {v : ℝ≥0} {k : ℕ} (hk : 2 ≤ k)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → ℝ} {i : Fin k}
    (hXm : ∀ j, Measurable (X j))
    (hXindep : iIndepFun X P)
    (hXident : ∀ j, IdentDistrib (X j) (X i) P P)
    (hsum : IdentDistrib (fun ω => ∑ j, X j ω) Real.exp P (gaussianReal m v))
    (n : ℕ) :
    rootMoment m v k n = ∫ ω, Real.exp (-X i ω) ^ n ∂P := by
  have hf_meas : Measurable (fun y : ℝ => Real.exp (-(n : ℝ) * y)) := by fun_prop
  have h1 : ∫ z, Real.exp (-(n : ℝ) * Real.exp z) ∂gaussianReal m v =
      ∫ ω, Real.exp (-(n : ℝ) * ∑ j, X j ω) ∂P :=
    ((hsum.comp hf_meas).integral_eq).symm
  have h2 : (fun ω => Real.exp (-(n : ℝ) * ∑ j, X j ω)) =
      fun ω => ∏ j : Fin k, Real.exp (-(n : ℝ) * X j ω) := by
    funext ω
    rw [Finset.mul_sum, Real.exp_sum]
  have h3 : ∫ ω, ∏ j : Fin k, Real.exp (-(n : ℝ) * X j ω) ∂P =
      ∏ j : Fin k, ∫ ω, Real.exp (-(n : ℝ) * X j ω) ∂P :=
    hXindep.integral_fun_prod_comp (fun j => (hXm j).aemeasurable)
      (fun _ => (by fun_prop : Continuous fun y : ℝ => Real.exp (-(n : ℝ) * y)).aestronglyMeasurable)
  have h4 : ∀ j : Fin k, ∫ ω, Real.exp (-(n : ℝ) * X j ω) ∂P =
      ∫ ω, Real.exp (-(n : ℝ) * X i ω) ∂P :=
    fun j => ((hXident j).comp hf_meas).integral_eq
  have h5 : ∫ z, Real.exp (-(n : ℝ) * Real.exp z) ∂gaussianReal m v =
      (∫ ω, Real.exp (-(n : ℝ) * X i ω) ∂P) ^ k := by
    rw [h1, h2, h3]
    simp_rw [h4]
    simp
  have hnonneg : 0 ≤ ∫ ω, Real.exp (-(n : ℝ) * X i ω) ∂P :=
    integral_nonneg fun ω => (Real.exp_pos _).le
  have hk_ne : (k : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : k ≠ 0)
  have h6 : rootMoment m v k n = ∫ ω, Real.exp (-(n : ℝ) * X i ω) ∂P := by
    unfold rootMoment
    rw [h5, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg, mul_one_div_cancel hk_ne, Real.rpow_one]
  rw [h6]
  congr 1
  funext ω
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma integrable_exp_neg_pow
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hXm : Measurable X) (hXnn : ∀ᵐ ω ∂P, 0 ≤ X ω) (j : ℕ) :
    Integrable (fun ω => Real.exp (-X ω) ^ j) P := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun ω => Real.exp (-X ω) ^ j).aestronglyMeasurable
  · filter_upwards [hXnn] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le j)]
    have hle : Real.exp (-X ω) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
    exact pow_le_one₀ (Real.exp_pos _).le hle

lemma momentSum_eq_integral_eval
    {m : ℝ} {v : ℝ≥0} {k : ℕ} (hk : 2 ≤ k)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → ℝ} {i : Fin k}
    (hXm : ∀ j, Measurable (X j))
    (hXindep : iIndepFun X P)
    (hXident : ∀ j, IdentDistrib (X j) (X i) P P)
    (hsum : IdentDistrib (fun ω => ∑ j, X j ω) Real.exp P (gaussianReal m v))
    (hXnn : ∀ᵐ ω ∂P, 0 ≤ X i ω) (p : ℝ[X]) :
    momentSum (rootMoment m v k) p = ∫ ω, p.eval (Real.exp (-X i ω)) ∂P := by
  unfold momentSum Polynomial.sum
  have hterm : ∀ j ∈ p.support, p.coeff j * rootMoment m v k j =
      ∫ ω, p.coeff j * Real.exp (-X i ω) ^ j ∂P := by
    intro j _
    rw [rootMoment_eq_integral hk hXm hXindep hXident hsum j, integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finset_sum]
  · congr 1
    funext ω
    rw [Polynomial.eval_eq_sum]
    rfl
  · intro j _
    exact (integrable_exp_neg_pow (hXm i) hXnn j).const_mul (p.coeff j)

lemma cutoff_nonneg (x : ℝ) (j : ℕ) (y : I) : 0 ≤ cutoff x j y := by
  exact le_max_left _ _

lemma cutoff_le_one (x : ℝ) (j : ℕ) (y : I) : cutoff x j y ≤ 1 := by
  unfold cutoff
  simp only [ContinuousMap.coe_mk, max_le_iff]
  refine ⟨zero_le_one, ?_⟩
  have h1 : (0 : ℝ) ≤ (j : ℝ) * max 0 (Real.exp (-x) - (y : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg j) (le_max_left _ _)
  linarith

lemma bernsteinApproximation_cutoff_nonneg (x : ℝ) (j n : ℕ) (y : I) :
    0 ≤ bernsteinApproximation n (cutoff x j) y := by
  rw [bernsteinApproximation.apply]
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg bernstein_nonneg (cutoff_nonneg x j (bernstein.z r))

lemma bernsteinApproximation_cutoff_le_one (x : ℝ) (j n : ℕ) (y : I) :
    bernsteinApproximation n (cutoff x j) y ≤ 1 := by
  rw [bernsteinApproximation.apply]
  calc
    ∑ r : Fin (n + 1), bernstein n r y • cutoff x j (bernstein.z r)
      ≤ ∑ r : Fin (n + 1), bernstein n r y * 1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (cutoff_le_one x j (bernstein.z r)) bernstein_nonneg
    _ = 1 := by simp [bernstein.probability]

lemma recoveredCDF_eq_cdf
    {m : ℝ} {v : ℝ≥0} {k : ℕ} (hk : 2 ≤ k)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → ℝ} {i : Fin k}
    (hXm : ∀ j, Measurable (X j))
    (hXindep : iIndepFun X P)
    (hXident : ∀ j, IdentDistrib (X j) (X i) P P)
    (hsum : IdentDistrib (fun ω => ∑ j, X j ω) Real.exp P (gaussianReal m v))
    (x : ℝ) :
    recoveredCDF m v k x = cdf (P.map (X i)) x := by
  have hXnn : ∀ᵐ ω ∂P, 0 ≤ X i ω :=
    ae_nonneg_of_iid_sum_lognormal hk hXindep hXident hsum
  let Y : Ω → I := fun ω => Set.projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-X i ω))
  have hYm : Measurable Y := continuous_projIcc.measurable.comp (by fun_prop : Measurable fun ω => Real.exp (-X i ω))
  have hYae : ∀ᵐ ω ∂P, (Y ω : ℝ) = Real.exp (-X i ω) := by
    filter_upwards [hXnn] with ω hω
    have hmem : Real.exp (-X i ω) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  have hinner_eq : ∀ j n : ℕ,
      (∑ r : Fin (n + 1), cutoff x j (bernstein.z r) *
        momentSum (rootMoment m v k) (bernsteinPolynomial ℝ n (r : ℕ))) =
      ∫ ω, bernsteinApproximation n (cutoff x j) (Y ω) ∂P := by
    intro j n
    have hstep1 : ∀ r : Fin (n + 1),
        cutoff x j (bernstein.z r) *
          momentSum (rootMoment m v k) (bernsteinPolynomial ℝ n (r : ℕ)) =
        ∫ ω, cutoff x j (bernstein.z r) *
          (bernsteinPolynomial ℝ n (r : ℕ)).eval (Real.exp (-X i ω)) ∂P := by
      intro r
      rw [momentSum_eq_integral_eval hk hXm hXindep hXident hsum hXnn, integral_const_mul]
    rw [Finset.sum_congr rfl fun r _ => hstep1 r, ← integral_finset_sum]
    · refine integral_congr_ae ?_
      filter_upwards [hYae] with ω hω
      rw [bernsteinApproximation.apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_eq_mul, mul_comm, ← hω]
      rfl
    · intro r _
      have hint_eval : Integrable (fun ω => (bernsteinPolynomial ℝ n (r : ℕ)).eval (Real.exp (-X i ω))) P := by
        refine (integrable_const ((bernsteinPolynomial ℝ n (r : ℕ)).support.sum fun d => |(bernsteinPolynomial ℝ n (r : ℕ)).coeff d|)).mono' ?_ ?_
        · exact ((bernsteinPolynomial ℝ n (r : ℕ)).continuous.measurable.comp
            (by fun_prop : Measurable fun ω => Real.exp (-X i ω))).aestronglyMeasurable
        · filter_upwards [hXnn] with ω hω
          rw [Polynomial.eval_eq_sum, Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le d)]
          have hle : Real.exp (-X i ω) ^ d ≤ 1 :=
            pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω))
          nlinarith [abs_nonneg ((bernsteinPolynomial ℝ n (r : ℕ)).coeff d)]
      exact hint_eval.const_mul _
  have hinner_lim : ∀ j : ℕ,
      (limUnder atTop fun n : ℕ =>
        ∑ r : Fin (n + 1), cutoff x j (bernstein.z r) *
          momentSum (rootMoment m v k) (bernsteinPolynomial ℝ n (r : ℕ))) =
      ∫ ω, cutoff x j (Y ω) ∂P := by
    intro j
    simp_rw [hinner_eq j]
    have htend : Tendsto (fun n : ℕ => ∫ ω, bernsteinApproximation n (cutoff x j) (Y ω) ∂P)
        atTop (𝓝 (∫ ω, cutoff x j (Y ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro n
        exact ((bernsteinApproximation n (cutoff x j)).continuous.measurable.comp hYm).aestronglyMeasurable
      · intro n
        refine ae_of_all P fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (bernsteinApproximation_cutoff_nonneg x j n (Y ω))]
        exact bernsteinApproximation_cutoff_le_one x j n (Y ω)
      · refine ae_of_all P fun ω => ?_
        have hunif := bernsteinApproximation_uniform (cutoff x j)
        exact ((continuous_eval_const (Y ω)).tendsto _).comp hunif
    exact htend.limUnder_eq
  unfold recoveredCDF
  simp_rw [hinner_lim]
  have hprob_map : IsProbabilityMeasure (P.map (X i)) :=
    Measure.isProbabilityMeasure_map (hXm i).aemeasurable
  have hcdf_int : ∫ ω, ((X i)⁻¹' Iic x).indicator (1 : Ω → ℝ) ω ∂P = cdf (P.map (X i)) x := by
    rw [integral_indicator_one (measurableSet_Iic.preimage (hXm i)), cdf_eq_real,
      map_measureReal_apply (hXm i) measurableSet_Iic]
  rw [← hcdf_int]
  have houter_tend : Tendsto (fun j : ℕ => ∫ ω, cutoff x j (Y ω) ∂P) atTop
      (𝓝 (∫ ω, ((X i)⁻¹' Iic x).indicator (1 : Ω → ℝ) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro j
      exact ((cutoff x j).continuous.measurable.comp hYm).aestronglyMeasurable
    · intro j
      refine ae_of_all P fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg x j (Y ω))]
      exact cutoff_le_one x j (Y ω)
    · filter_upwards [hYae] with ω hω
      by_cases hx : X i ω ≤ x
      · have hmem : ω ∈ (X i)⁻¹' Iic x := hx
        rw [Set.indicator_of_mem hmem]
        have hconst : ∀ j : ℕ, cutoff x j (Y ω) = 1 := by
          intro j
          unfold cutoff
          simp only [ContinuousMap.coe_mk, hω]
          have hle : Real.exp (-x) - Real.exp (-X i ω) ≤ 0 := by
            linarith [Real.exp_le_exp.mpr (neg_le_neg hx)]
          rw [max_eq_left hle, mul_zero, sub_zero, max_eq_right zero_le_one]
        simp_rw [hconst]
        exact tendsto_const_nhds
      · have hnotmem : ω ∉ (X i)⁻¹' Iic x := hx
        rw [Set.indicator_of_notMem hnotmem]
        have hlt : x < X i ω := lt_of_not_ge hx
        have hd_pos : 0 < Real.exp (-x) - Real.exp (-X i ω) := by
          linarith [Real.exp_lt_exp.mpr (neg_lt_neg hlt)]
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / (Real.exp (-x) - Real.exp (-X i ω)))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun j hj => ?_
        unfold cutoff
        simp only [ContinuousMap.coe_mk, hω]
        rw [max_eq_right hd_pos.le]
        have hge : 1 ≤ (j : ℝ) * (Real.exp (-x) - Real.exp (-X i ω)) := by
          have hj' : 1 / (Real.exp (-x) - Real.exp (-X i ω)) ≤ (j : ℝ) :=
            hN.trans (Nat.cast_le.mpr hj)
          exact (div_le_iff₀ hd_pos).mp hj'
        exact max_eq_left (by linarith)
  exact houter_tend.limUnder_eq

lemma sInf_cdf_le_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    sInf {y : ℝ | u ≤ cdf μ y} ≤ x ↔ u ≤ cdf μ x := by
  set S : Set ℝ := {y : ℝ | u ≤ cdf μ y}
  have hS_ne : S.Nonempty := by
    have hev := (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)
    obtain ⟨y, hy⟩ := hev.exists
    exact ⟨y, hy.le⟩
  have hS_bdd : BddBelow S := by
    have hev := (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)
    obtain ⟨y₀, hy₀⟩ := hev.exists
    refine ⟨y₀, fun y hy => ?_⟩
    by_contra hlt
    have h1 : cdf μ y ≤ cdf μ y₀ := monotone_cdf μ (le_of_not_ge hlt)
    exact not_lt.mpr (hy.trans h1) hy₀
  constructor
  · intro hle
    have hcont : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x)
    have hev : ∀ᶠ y in 𝓝[>] x, u ≤ cdf μ y := by
      refine eventually_nhdsWithin_of_forall fun y (hy : x < y) => ?_
      have hlt : sInf S < y := lt_of_le_of_lt hle hy
      obtain ⟨z, hzS, hzy⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
      exact hzS.trans (monotone_cdf μ hzy.le)
    exact ge_of_tendsto hcont hev
  · intro hux
    exact csInf_le hS_bdd hux

lemma measurable_sample_of_eq_cdf
    {m : ℝ} {v : ℝ≥0} {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hrec : ∀ x, recoveredCDF m v k x = cdf μ x) :
    Measurable (sample m v k) := by
  refine measurable_of_Iic fun x => ?_
  have hpre : (sample m v k)⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {u : ℝ | (0 : ℝ) ≤ x}) := by
    ext u
    simp only [mem_preimage, mem_Iic, sample, hrec, mem_union, mem_inter_iff, mem_compl_iff,
      mem_setOf_eq]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, sInf_cdf_le_iff hu x]
    · simp [hu]
  rw [hpre]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter ?_)
  by_cases hx : (0 : ℝ) ≤ x
  · convert MeasurableSet.univ
    ext u
    simp [hx]
  · convert MeasurableSet.empty
    ext u
    simp [hx]

lemma map_sample_eq_of_eq_cdf
    {m : ℝ} {v : ℝ≥0} {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hrec : ∀ x, recoveredCDF m v k x = cdf μ x) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (sample m v k) = μ := by
  have hmeas : Measurable (sample m v k) := measurable_sample_of_eq_cdf hrec
  have hprob_vol : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hprob_map : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map (sample m v k)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (measurableSet_Iic.preimage hmeas)]
  have hset : (sample m v k)⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, sample, hrec]
    constructor
    · rintro ⟨h1, hu⟩
      rw [if_pos hu] at h1
      exact ⟨hu, (sInf_cdf_le_iff hu x).mp h1⟩
    · rintro ⟨hu, h2⟩
      rw [if_pos hu]
      exact ⟨(sInf_cdf_le_iff hu x).mpr h2, hu⟩
  rw [hset, ← ofReal_cdf μ x]
  have hsub1 : Ioo (0 : ℝ) (cdf μ x) ⊆ Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) := by
    intro u hu
    exact ⟨⟨hu.1, hu.2.trans_le (cdf_le_one μ x)⟩, hu.2.le⟩
  have hsub2 : Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) ⊆ Icc (0 : ℝ) (cdf μ x) := by
    intro u hu
    exact ⟨hu.1.1.le, hu.2⟩
  refine le_antisymm ?_ ?_
  · calc
      volume (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x))
        ≤ volume (Icc (0 : ℝ) (cdf μ x)) := measure_mono hsub2
      _ = ENNReal.ofReal (cdf μ x) := by rw [Real.volume_Icc, sub_zero]
  · calc
      ENNReal.ofReal (cdf μ x)
        = volume (Ioo (0 : ℝ) (cdf μ x)) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) := measure_mono hsub1

end Helpers

end OMA.P_mo_339271

theorem OMA.solution : type_of% @OMA.S_mo_339271.main := by
  intro m v k hk Ω _ P _ X i hXm hXindep hXident hsum
  have hrec : ∀ x, recoveredCDF m v k x = cdf (P.map (X i)) x :=
    fun x => OMA.P_mo_339271.recoveredCDF_eq_cdf hk hXm hXindep hXident hsum x
  have hprob : IsProbabilityMeasure (P.map (X i)) :=
    Measure.isProbabilityMeasure_map (hXm i).aemeasurable
  refine ⟨hrec, ?_, ?_⟩
  · exact OMA.P_mo_339271.measurable_sample_of_eq_cdf hrec
  · exact OMA.P_mo_339271.map_sample_eq_of_eq_cdf hrec
