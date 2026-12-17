import OMAStatements.S_mo_111088

open OMA.S_mo_111088
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal RealInnerProductSpace Classical

namespace OMA.P_mo_111088

lemma abs_integral_le_integral_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    |∫ a, f a ∂μ| ≤ ∫ a, ‖f a‖ ∂μ := by
  simpa only [← Real.norm_eq_abs] using norm_integral_le_integral_norm f

/-! Section 1: Case n = 0 and translation to the origin -/

lemma exitDelay_zero_dim {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 0)) (xbar : EuclideanSpace ℝ (Fin 0))
    (tbar η : ℝ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin 0)) (t₀ : ℝ)
    (ht : |t₀ - tbar| < η) (ω : Ω) :
    exitDelay W xbar tbar η x₀ t₀ ω = ⟨tbar + η - t₀, by linarith [(abs_lt.mp ht).2]⟩ := by
  unfold exitDelay
  set s₀ : ℝ≥0 := ⟨tbar + η - t₀, by linarith [(abs_lt.mp ht).2]⟩
  have hmem : ∀ s : ℝ≥0,
      (η ≤ Real.sqrt (‖x₀ + W s ω - xbar‖ ^ 2 + (t₀ + (s : ℝ) - tbar) ^ 2)) ↔ s₀ ≤ s := by
    intro s
    have hnorm : ‖x₀ + W s ω - xbar‖ = 0 := by
      have : x₀ + W s ω - xbar = 0 := Subsingleton.elim _ _
      simp [this]
    rw [hnorm, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    constructor
    · intro h
      have h1 : t₀ + (s : ℝ) - tbar ≥ η ∨ t₀ + (s : ℝ) - tbar ≤ -η := by
        rcases le_or_gt 0 (t₀ + (s : ℝ) - tbar) with hnn | hneg
        · left; rwa [abs_of_nonneg hnn] at h
        · right; rw [abs_of_neg hneg] at h; linarith
      rcases h1 with h1 | h1
      · change tbar + η - t₀ ≤ (s : ℝ)
        linarith

      · exfalso
        have hs : (0 : ℝ) ≤ s := s.2
        linarith [(abs_lt.mp ht).1]
    · intro h
      have hs : tbar + η - t₀ ≤ (s : ℝ) := h

      have hpos : 0 ≤ t₀ + (s : ℝ) - tbar := by linarith
      rw [abs_of_nonneg hpos]
      linarith
  have hset : {s : ℝ≥0 | η ≤ Real.sqrt (‖x₀ + W s ω - xbar‖ ^ 2 + (t₀ + (s : ℝ) - tbar) ^ 2)} =
      Ici s₀ := by
    ext s; exact hmem s
  rw [hset, csInf_Ici]

lemma main_zero (xbar : EuclideanSpace ℝ (Fin 0)) (tbar η : ℝ) (hη : 0 < η)
    (f : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 0)) :
    DifferentiableAt ℝ (F P W xbar tbar η f) (xbar, tbar) := by
  have hnhds : {p : EuclideanSpace ℝ (Fin 0) × ℝ | |p.2 - tbar| < η} ∈ 𝓝 (xbar, tbar) := by
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 0) × ℝ | |p.2 - tbar| < η} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
    exact hopen.mem_nhds (by simpa using hη)
  have heq : F P W xbar tbar η f =ᶠ[𝓝 (xbar, tbar)] fun _ => f (xbar, tbar + η) := by
    filter_upwards [hnhds] with p hp
    unfold F
    have hpt : ∀ ω, f (p.1 + W (exitDelay W xbar tbar η p.1 p.2 ω) ω,
        p.2 + (exitDelay W xbar tbar η p.1 p.2 ω : ℝ)) = f (xbar, tbar + η) := by
      intro ω
      rw [exitDelay_zero_dim W xbar tbar η hη p.1 p.2 hp ω]
      congr 1
      refine Prod.ext (Subsingleton.elim _ _) ?_
      change p.2 + (tbar + η - p.2) = tbar + η
      ring

    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  exact (differentiableAt_const _).congr_of_eventuallyEq heq

lemma exitDelay_translate {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n))
    (tbar η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) :
    exitDelay W xbar tbar η (xbar + x) (tbar + t) ω =
      exitDelay W 0 0 η x t ω := by
  unfold exitDelay
  congr 1
  ext s
  have h1 : xbar + x + W s ω - xbar = x + W s ω - 0 := by abel
  have h2 : tbar + t + (s : ℝ) - tbar = t + (s : ℝ) - 0 := by ring
  simp only [Set.mem_setOf_eq, h1, h2]

lemma F_translate {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n))
    (tbar η : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    F P W xbar tbar η f (xbar + p.1, tbar + p.2) =
      F P W 0 0 η (fun q => f (xbar + q.1, tbar + q.2)) p := by
  unfold F
  congr 1
  ext ω
  rw [exitDelay_translate]
  congr 1
  ext
  · simp [add_assoc]
  · simp [add_assoc]

/-! Section 2: Heat kernel, Gaussian densities, and analytic bounds -/

noncomputable def heatKernel (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  if 0 < s then (2 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * s)) else 0

noncomputable def heatKernelGrad (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) (i : Fin n) : ℝ :=
  if 0 < s then -(z i / s) * heatKernel n z s else 0

lemma heatKernel_nonneg (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    0 ≤ heatKernel n z s := by
  unfold heatKernel
  split_ifs with hs
  · positivity
  · exact le_rfl

lemma heatKernel_of_pos (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    heatKernel n z s = (2 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * s)) :=
  if_pos hs

lemma heatKernel_of_nonpos (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ≤ 0) :
    heatKernel n z s = 0 :=
  if_neg (not_lt.mpr hs)

lemma heatKernelGrad_of_pos (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    heatKernelGrad n z s i = -(z i / s) * heatKernel n z s :=
  if_pos hs

lemma heatKernelGrad_of_nonpos (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ≤ 0) (i : Fin n) :
    heatKernelGrad n z s i = 0 :=
  if_neg (not_lt.mpr hs)

lemma prod_gaussianPDFReal_eq_heatKernel (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    (∏ i : Fin n, gaussianPDFReal 0 s (z i)) = heatKernel n z (s : ℝ) := by
  rw [heatKernel_of_pos n z hs]
  simp_rw [gaussianPDFReal, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have h1 : ((√(2 * Real.pi * (s : ℝ)))⁻¹) ^ n = (2 * Real.pi * (s : ℝ)) ^ (-(n : ℝ) / 2) := by
    have hpos : 0 < 2 * Real.pi * (s : ℝ) := by positivity
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      ← Real.rpow_neg hpos.le]
    congr 1
    ring
  have h2 : (∑ i : Fin n, -(z i) ^ 2 / (2 * (s : ℝ))) = -‖z‖ ^ 2 / (2 * (s : ℝ)) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, PiLp.norm_sq_eq_of_L2]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

lemma integral_heatKernel (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z s = 1 := by
  set s' : ℝ≥0 := ⟨s, hs.le⟩
  have hs' : s' ≠ 0 := by
    intro h
    have : (s' : ℝ) = 0 := by rw [h]; rfl
    exact hs.ne' this
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have heq : (fun x : Fin n → ℝ => heatKernel n ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x) s) =
      fun x => ∏ i : Fin n, gaussianPDFReal 0 s' (x i) := by
    ext x
    symm
    exact prod_gaussianPDFReal_eq_heatKernel n _ hs
  rw [MeasurableEquiv.symm_symm, heq]
  have hpi : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
    rfl
  rw [hpi, integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (r : ℝ) => gaussianPDFReal 0 s' r)]
  simp [integral_gaussianPDFReal_eq_one 0 hs']

lemma integrable_heatKernel (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z s) := by
  set s' : ℝ≥0 := ⟨s, hs.le⟩
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have heq : (fun x : Fin n → ℝ => heatKernel n ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x) s) =
      fun x => ∏ i : Fin n, gaussianPDFReal 0 s' (x i) := by
    ext x
    symm
    exact prod_gaussianPDFReal_eq_heatKernel n _ hs
  rw [MeasurableEquiv.symm_symm, Function.comp_def, heq]
  have hpi : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
    rfl
  rw [hpi]
  exact Integrable.fintype_prod (fun _ : Fin n => integrable_gaussianPDFReal 0 s')

lemma IsStdBrownian.ae_continuous {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P) :
    ∀ᵐ ω ∂P, Continuous (W · ω) := by
  have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin n, Continuous (fun t => W t ω i) :=
    ae_all_iff.mpr fun i => (hW.1 i).cont
  filter_upwards [hcoord] with ω hω
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.comp (continuous_pi hω)

lemma IsStdBrownian.ae_eval_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P) :
    ∀ᵐ ω ∂P, W 0 ω = 0 := by
  have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin n, W 0 ω i = 0 :=
    ae_all_iff.mpr fun i => (hW.1 i).eval_zero_ae_eq_zero
  filter_upwards [hcoord] with ω hω
  ext i
  exact hω i

lemma IsStdBrownian.aemeasurable_eval {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P) (t : ℝ≥0) :
    AEMeasurable (W t) P := by
  have hcoord : ∀ i : Fin n, AEMeasurable (fun ω => W t ω i) P :=
    fun i => (hW.1 i).aemeasurable t
  have hpi : AEMeasurable (fun ω (i : Fin n) => W t ω i) P :=
    aemeasurable_pi_iff.mpr hcoord
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp_aemeasurable hpi

lemma IsStdBrownian.map_eval {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hW : IsStdBrownian W P) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    P.map (W t) = volume.withDensity (fun z : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (heatKernel n z (t : ℝ))) := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at ht; simp at ht
  have hind : iIndepFun (fun (i : Fin n) (ω : Ω) => W t ω i) P :=
    hW.2.comp (fun (_ : Fin n) (f : ℝ≥0 → ℝ) => f t) (fun _ => measurable_pi_apply t)
  have hmap_pi : P.map (fun ω (i : Fin n) => W t ω i) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 t) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hW.1 i).aemeasurable t)).mp hind]
    congr 1
    funext i
    exact ((hW.1 i).hasLaw_eval t).map_eq
  have hW_eq : W t = (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ∘ (fun ω (i : Fin n) => W t ω i) := rfl
  rw [hW_eq, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable
    (aemeasurable_pi_iff.mpr fun i => (hW.1 i).aemeasurable t), hmap_pi]
  have hdens_pi : Measure.pi (fun _ : Fin n => gaussianReal 0 t) =
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).withDensity
        (fun x : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 t (x i)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind_eq : (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 t (x i)) =
        fun x => ENNReal.ofReal (∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 t) (x i)) := by
      ext x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 t _) _)]
        exact Finset.prod_congr rfl fun i _ => by
          rw [Set.indicator_of_mem (hx i trivial), gaussianPDF_def]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
        rcases hx with ⟨i₀, hi₀⟩
        rw [Finset.prod_eq_zero (f := fun i => (s i).indicator (gaussianPDFReal 0 t) (x i))
          (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _), ENNReal.ofReal_zero]
    rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 t).indicator (hs i))
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
        Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 t _) _),
      integral_fintype_prod_eq_prod (f := fun i r => (s i).indicator (gaussianPDFReal 0 t) r),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun r =>
        Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 t _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 t).indicator (hs i))
      (ae_of_all _ fun r => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 t _) _),
      gaussianReal_of_var_ne_zero 0 ht0, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
    congr 1; ext r
    by_cases hr : r ∈ s i
    · simp [hr, gaussianPDF_def]
    · simp [hr]
  rw [hdens_pi]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  have hvol : (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)) = volume := hmp.map_eq
  ext s hs
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hs,
    withDensity_apply _ ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hs),
    withDensity_apply _ hs, ← hvol]
  rw [← lintegral_indicator ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hs),
    ← lintegral_indicator hs,
    lintegral_map' ((Measurable.ennreal_ofReal (by
      simp_rw [heatKernel, if_pos ht]; fun_prop)).indicator hs).aemeasurable
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable]
  congr 1
  ext x
  by_cases hx : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' s from hx),
        ← prod_gaussianPDFReal_eq_heatKernel n _ ht]
    change (∏ i, gaussianPDF 0 t (x i)) = ENNReal.ofReal (∏ i, gaussianPDFReal 0 t (x i))
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 t (x i))]
    rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' s from hx)]

lemma IsStdBrownian.integral_eval {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hW : IsStdBrownian W P) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g (P.map (W t))) :
    ∫ ω, g (W t ω) ∂P = ∫ z, g z * heatKernel n z (t : ℝ) := by
  rw [← integral_map (IsStdBrownian.aemeasurable_eval hW t) hg, IsStdBrownian.map_eval hW ht,
    integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    ext z
    rw [ENNReal.toReal_ofReal (heatKernel_nonneg n z t), smul_eq_mul, mul_comm]
  · unfold heatKernel
    simp only [if_pos ht]
    fun_prop
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

lemma IsStdBrownian.shift {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P) (s : ℝ≥0) :
    IsStdBrownian (fun t ω => W (s + t) ω - W s ω) P := by
  refine ⟨fun i => (hW.1 i).shift s, ?_⟩
  let φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t => f (s + t) - f s
  have hφ : Measurable φ := by
    rw [measurable_pi_iff]
    intro t
    exact (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
  exact hW.2.comp (fun _ => φ) (fun _ => hφ)

lemma path_meas {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℝ≥0 → Ω → E}
    (hm : ∀ t, AEMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω t => X t ω) P := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  choose u hu ht using fun t => mem_closure_iff_seq_limit.mp (hd t)
  let Y t := (hm t).mk (X t)
  refine ⟨fun ω t => limUnder atTop (fun k => Y (u t k) ω), ?_, ?_⟩
  · refine measurable_pi_lambda _ fun t => ?_
    exact (StronglyMeasurable.limUnder (l := atTop)
      (f := fun k => Y (u t k)) (fun k => (hm _).measurable_mk.stronglyMeasurable)).measurable
  · have he : ∀ᵐ ω ∂P, ∀ t ∈ D, X t ω = Y t ω :=
      (ae_ball_iff hD).mpr fun t _ => (hm t).ae_eq_mk
    filter_upwards [hc, he] with ω hω hw
    funext t
    exact (Tendsto.limUnder_eq (((hω.tendsto t).comp (ht t)).congr'
      (Eventually.of_forall fun k => hw _ (hu t k)))).symm

lemma IsStdBrownian.indepFun_shift {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hW : IsStdBrownian W P) (s : ℝ≥0) :
    IndepFun (fun ω (t : ℝ≥0) => W (s + t) ω - W s ω)
      (fun ω (t : Set.Iic s) => W t ω) P := by
  let X : Fin n → Ω → (ℝ≥0 → ℝ) := fun i ω t => W (s + t) ω i - W s ω i
  let Y : Fin n → Ω → (Set.Iic s → ℝ) := fun i ω t => W t ω i
  have hXY_ind : ∀ i : Fin n, IndepFun (X i) (Y i) P :=
    fun i => (hW.1 i).toIsPreBrownianReal.indepFun_shift s
  have hpair_ind : iIndepFun (fun i ω => (X i ω, Y i ω)) P := by
    let ψ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) × (Set.Iic s → ℝ) :=
      fun f => (fun t => f (s + t) - f s, fun t => f t.1)
    have hψ : Measurable ψ := by
      refine Measurable.prodMk ?_ ?_
      · rw [measurable_pi_iff]; intro t
        exact (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
      · rw [measurable_pi_iff]; intro t
        exact measurable_pi_apply t.1
    exact hW.2.comp (fun _ => ψ) (fun _ => hψ)
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i =>
    path_meas ((hW.1 i).shift s).toIsPreBrownianReal.aemeasurable ((hW.1 i).shift s).cont
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i =>
    (measurable_pi_lambda (fun g : ℝ≥0 → ℝ => fun t : Set.Iic s => g t.1)
      (fun t => measurable_pi_apply t.1)).comp_aemeasurable
        (path_meas (hW.1 i).toIsPreBrownianReal.aemeasurable (hW.1 i).cont)

  have hind_pi : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (aemeasurable_pi_iff.mpr hX_meas) (aemeasurable_pi_iff.mpr hY_meas)]
    have h1 : P.map (fun ω => (fun i => X i ω, fun i => Y i ω)) =
        (P.map (fun ω i => (X i ω, Y i ω))).map
          (fun p : Fin n → (ℝ≥0 → ℝ) × (Set.Iic s → ℝ) => (fun i => (p i).1, fun i => (p i).2)) := by
      rw [AEMeasurable.map_map_of_aemeasurable]
      · rfl
      · exact (Measurable.prodMk
          (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i))
          (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))).aemeasurable
      · exact aemeasurable_pi_iff.mpr fun i => (hX_meas i).prodMk (hY_meas i)
    rw [h1]
    have h2 : P.map (fun ω i => (X i ω, Y i ω)) =
        Measure.pi (fun i => (P.map (X i)).prod (P.map (Y i))) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map
        (fun i => (hX_meas i).prodMk (hY_meas i))).mp hpair_ind]
      congr 1; funext i
      exact (indepFun_iff_map_prod_eq_prod_map_map (hX_meas i) (hY_meas i)).mp (hXY_ind i)
    have hX_map : P.map (fun ω i => X i ω) = Measure.pi (fun i => P.map (X i)) :=
      (iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp
        (hpair_ind.comp (fun _ => Prod.fst) (fun _ => measurable_fst))
    have hY_map : P.map (fun ω i => Y i ω) = Measure.pi (fun i => P.map (Y i)) :=
      (iIndepFun_iff_map_fun_eq_pi_map hY_meas).mp
        (hpair_ind.comp (fun _ => Prod.snd) (fun _ => measurable_snd))
    rw [h2, hX_map, hY_map]
    haveI : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
      fun i => Measure.isProbabilityMeasure_map (hX_meas i)
    haveI : ∀ i, IsProbabilityMeasure (P.map (Y i)) :=
      fun i => Measure.isProbabilityMeasure_map (hY_meas i)
    exact (measurePreserving_arrowProdEquivProdArrow _ _ (Fin n)
      (fun i => P.map (X i)) (fun i => P.map (Y i))).map_eq

  let eX : (Fin n → ℝ≥0 → ℝ) → (ℝ≥0 → EuclideanSpace ℝ (Fin n)) :=
    fun f t => (MeasurableEquiv.toLp 2 (Fin n → ℝ)) (fun i => f i t)
  let eY : (Fin n → Set.Iic s → ℝ) → (Set.Iic s → EuclideanSpace ℝ (Fin n)) :=
    fun f t => (MeasurableEquiv.toLp 2 (Fin n → ℝ)) (fun i => f i t)
  have heX : Measurable eX := by
    rw [measurable_pi_iff]; intro t
    exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply t).comp (measurable_pi_apply i))
  have heY : Measurable eY := by
    rw [measurable_pi_iff]; intro t
    exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply t).comp (measurable_pi_apply i))
  exact hind_pi.comp heX heY

/-- Two standard n-dimensional Brownian motions have the same law on ℚ≥0 → EuclideanSpace ℝ (Fin n). -/
lemma IsStdBrownian.map_rat_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W W' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hW : IsStdBrownian W P) (hW' : IsStdBrownian W' P) :
    P.map (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω) = P.map (fun ω (q : ℚ≥0) => W' (q : ℝ≥0) ω) := by
  have hcoord : ∀ i : Fin n,
      P.map (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω i) = P.map (fun ω (q : ℚ≥0) => W' (q : ℝ≥0) ω i) := by
    intro i
    have h1 := path_meas (hW.1 i).toIsPreBrownianReal.aemeasurable (hW.1 i).cont
    have h2 := path_meas (hW'.1 i).toIsPreBrownianReal.aemeasurable (hW'.1 i).cont
    have heq := (map_eq_iff_forall_finset_map_restrict_eq h1 h2).mpr
      (fun I => ((hW.1 i).toIsPreBrownianReal.hasLaw I).map_eq.trans
        ((hW'.1 i).toIsPreBrownianReal.hasLaw I).map_eq.symm)
    let g := fun (γ : ℝ≥0 → ℝ) (q : ℚ≥0) => γ q
    have hg : Measurable g := measurable_pi_lambda _ fun q => measurable_pi_apply (q : ℝ≥0)
    have hh := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ.map g) heq
    dsimp only at hh
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h1,
      AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h2] at hh
    exact hh

  have hind1 : iIndepFun (fun (i : Fin n) (ω : Ω) (q : ℚ≥0) => W (q : ℝ≥0) ω i) P :=
    hW.2.comp (fun (_ : Fin n) (f : ℝ≥0 → ℝ) (q : ℚ≥0) => f q)
      (fun _ => measurable_pi_lambda _ fun q => measurable_pi_apply (q : ℝ≥0))
  have hind2 : iIndepFun (fun (i : Fin n) (ω : Ω) (q : ℚ≥0) => W' (q : ℝ≥0) ω i) P :=
    hW'.2.comp (fun (_ : Fin n) (f : ℝ≥0 → ℝ) (q : ℚ≥0) => f q)
      (fun _ => measurable_pi_lambda _ fun q => measurable_pi_apply (q : ℝ≥0))
  have hm1 : ∀ i, AEMeasurable (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω i) P :=
    fun i => aemeasurable_pi_iff.mpr fun q => (hW.1 i).aemeasurable q
  have hm2 : ∀ i, AEMeasurable (fun ω (q : ℚ≥0) => W' (q : ℝ≥0) ω i) P :=
    fun i => aemeasurable_pi_iff.mpr fun q => (hW'.1 i).aemeasurable q
  have hpi_eq : P.map (fun ω (i : Fin n) (q : ℚ≥0) => W (q : ℝ≥0) ω i) =
      P.map (fun ω (i : Fin n) (q : ℚ≥0) => W' (q : ℝ≥0) ω i) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm1).mp hind1,
      (iIndepFun_iff_map_fun_eq_pi_map hm2).mp hind2]
    congr 1; funext i; exact hcoord i
  let e : (Fin n → ℚ≥0 → ℝ) → (ℚ≥0 → EuclideanSpace ℝ (Fin n)) :=
    fun f q => (MeasurableEquiv.toLp 2 (Fin n → ℝ)) (fun i => f i q)
  have he : Measurable e := by
    rw [measurable_pi_iff]; intro q
    exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply q).comp (measurable_pi_apply i))
  have h1 : P.map (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω) =
      (P.map (fun ω (i : Fin n) (q : ℚ≥0) => W (q : ℝ≥0) ω i)).map e := by
    rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable (aemeasurable_pi_iff.mpr hm1)]; rfl
  have h2 : P.map (fun ω (q : ℚ≥0) => W' (q : ℝ≥0) ω) =
      (P.map (fun ω (i : Fin n) (q : ℚ≥0) => W' (q : ℝ≥0) ω i)).map e := by
    rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable (aemeasurable_pi_iff.mpr hm2)]; rfl
  rw [h1, h2, hpi_eq]

/-- Gaussian twelfth moment bound and Doob L^12 maximal inequality. -/
lemma integrable_pow_gaussianReal (k : ℕ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have hdom : Integrable (fun x : ℝ => (k.factorial : ℝ) * (Real.exp (1 * x) + Real.exp (-1 * x)))
      (gaussianReal 0 v) :=
    ((integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, one_mul, neg_one_mul]
  have h1 : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
    Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg hx]; linarith [Real.exp_pos x]
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc |x| ^ k = (k.factorial : ℝ) * (|x| ^ k / (k.factorial : ℝ)) := by field_simp [hfac.ne']
    _ ≤ (k.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by gcongr; exact h1.trans h2

lemma integral_pow_twelve_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 v) = (v : ℝ) ^ 6 * ∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp [NNReal.sq_sqrt]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have h4 : ∀ x : ℝ, (√(v : ℝ) * x) ^ 12 = (v : ℝ) ^ 6 * x ^ 12 := by
    intro x
    have hsq : √(v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.2
    calc (√(v : ℝ) * x) ^ 12 = (√(v : ℝ) ^ 2) ^ 6 * x ^ 12 := by ring
      _ = (v : ℝ) ^ 6 * x ^ 12 := by rw [hsq]
  simp_rw [h4, integral_const_mul]

lemma pow_tangent (a b : ℝ) : a^12 + 12 * (a^11 * (b-a)) ≤ b^12 := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^12) := Even.convexOn_pow (by decide)
  have hd : HasDerivAt (fun x : ℝ => x^12) (12*a^11) a := by
    simpa using (hasDerivAt_pow 12 a)
  rcases lt_trichotomy a b with h|h|h
  · have ht := hc.le_slope_of_hasDerivAt trivial trivial h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at ht
    linarith
  · subst b; simp
  · have ht := hc.slope_le_of_hasDerivAt trivial trivial h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at ht
    linarith

lemma int_powB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) (r : ℕ) :
    Integrable (fun ω => (B t ω)^r) P := by
  have hi := integrable_pow_gaussianReal r t
  rw [← (hB.hasLaw_eval t).map_eq] at hi
  exact hi.comp_aemeasurable (hB.aemeasurable t)

set_option maxHeartbeats 900000 in

lemma prob_sup_abs_gt_le_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {h : ℝ≥0} (hh : 0 < (h : ℝ)) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ c < |B s ω|} ≤
      (h : ℝ) ^ 6 * (∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 1)) / c ^ 12 := by
  set C4 := ∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 1)
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun x => by positivity
  -- Grid bound for each m : ℕ
  let grid (m : ℕ) (k : ℕ) : ℝ≥0 := ⟨(k : ℝ) * (h : ℝ) / (2 ^ m : ℝ), by positivity⟩
  have hgrid_le : ∀ m k, k ≤ 2 ^ m → grid m k ≤ h := by
    intro m k hk
    change (k : ℝ) * (h : ℝ) / (2 ^ m : ℝ) ≤ (h : ℝ)
    rw [div_le_iff₀ (by positivity)]
    have hk' : (k : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast hk
    nlinarith
  have hgrid_top : ∀ m, grid m (2 ^ m) = h := by
    intro m
    ext
    change ((↑((2 : ℕ) ^ m) : ℝ) * (h : ℝ) / (2 ^ m : ℝ)) = (h : ℝ)
    push_cast
    field_simp
  have hgrid_bound : ∀ m : ℕ,
      P.real {ω | ∃ k ≤ 2 ^ m, c < |B (grid m k) ω|} ≤ (h : ℝ) ^ 6 * C4 / c ^ 12 := by
    intro m
    set N := 2 ^ m
    let Bm (k : ℕ) : Ω → ℝ := (hB.aemeasurable (grid m k)).mk (B (grid m k))
    have hBm_meas : ∀ k, Measurable (Bm k) := fun k => (hB.aemeasurable (grid m k)).measurable_mk
    have hBm_ae : ∀ k, B (grid m k) =ᵐ[P] Bm k := fun k => (hB.aemeasurable (grid m k)).ae_eq_mk
    let E (k : ℕ) : Set Ω := {ω | c < |Bm k ω| ∧ ∀ j < k, |Bm j ω| ≤ c}
    have hE_meas : ∀ k, MeasurableSet (E k) := by
      intro k
      have he : E k = {ω | c < |Bm k ω|} ∩ ⋂ j < k, {ω | |Bm j ω| ≤ c} := by ext; simp [E]
      rw [he]
      exact (measurableSet_lt measurable_const (hBm_meas k).abs).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_le (hBm_meas j).abs measurable_const)
    have hE_disj : Pairwise (fun i j => Disjoint (E i) (E j)) := by

      intro i j hij
      rw [Set.disjoint_left]
      intro ω hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hi.1, hj.2 i hlt]
      · linarith [hj.1, hi.2 j hgt]
    have hE_union : (⋃ k ∈ Finset.range (N + 1), E k) =ᵐ[P]
        ({ω | ∃ k ≤ N, c < |B (grid m k) ω|} : Set Ω) := by
      have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (N + 1), B (grid m k) ω = Bm k ω :=
        ae_ball_iff (Finset.countable_toSet _) |>.mpr fun k _ => hBm_ae k
      filter_upwards [hall] with ω hω
      change (ω ∈ ⋃ k ∈ Finset.range (N + 1), E k) = (∃ k ≤ N, c < |B (grid m k) ω|)
      simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_setOf_eq, eq_iff_iff,E]
      constructor
      · rintro ⟨k, hk, hgt, _⟩
        exact ⟨k, hk, by rwa [hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]⟩
      · rintro ⟨k, hk, hgt⟩
        classical
        have hex : ∃ k, c < |Bm k ω| :=
          ⟨k, by rwa [← hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]⟩
        refine ⟨Nat.find hex, (Nat.find_min' hex (by
          rwa [← hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))])).trans hk,
          Nat.find_spec hex, fun j hj => not_lt.mp (Nat.find_min hex hj)⟩
    have hstep : ∀ k ∈ Finset.range (N + 1),
        c ^ 12 * P.real (E k) ≤ ∫ ω in E k, (B h ω) ^ 12 ∂P := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set tk := grid m k
      have htk_le : tk ≤ h := hgrid_le m k hkN
      set d : ℝ≥0 := h - tk
      have htk_add : tk + d = h := add_tsub_cancel_of_le htk_le
      let Δ : Ω → ℝ := fun ω => B h ω - B tk ω
      have hΔ_law : HasLaw Δ (gaussianReal 0 d) P := by
        have hsh := (hB.shift tk).hasLaw_eval d
        simpa [Δ, htk_add] using hsh
      have hind_shift := hB.toIsPreBrownianReal.indepFun_shift tk
      have hΔ_eq : Δ = (fun f : ℝ≥0 → ℝ => f d) ∘ (fun ω (t : ℝ≥0) => B (tk + t) ω - B tk ω) := by
        ext ω; simp [Δ, htk_add]
      have hE_func : ∃ φ : (Set.Iic tk → ℝ) → ℝ, Measurable φ ∧
          (fun ω => (E k).indicator (fun ω' => Bm k ω') ω) =ᵐ[P]
          φ ∘ (fun ω (t : Set.Iic tk) => B t ω) := by
        let u (j : ℕ) : Set.Iic tk := ⟨min (grid m j) tk, Set.mem_Iic.mpr (min_le_right _ _)⟩
        have hu : ∀ j ≤ k, (u j).1 = grid m j := by
          intro j hj
          apply min_eq_left
          change (j : ℝ) * (h : ℝ) / (2 ^ m : ℝ) ≤ (k : ℝ) * (h : ℝ) / (2 ^ m : ℝ)
          gcongr
        let φ : (Set.Iic tk → ℝ) → ℝ := fun f =>
          if c < |f (u k)| ∧ ∀ j < k, |f (u j)| ≤ c then f (u k) else 0
        refine ⟨φ, ?_, ?_⟩
        · have hcond : MeasurableSet {f : Set.Iic tk → ℝ |
              c < |f (u k)| ∧ ∀ j < k, |f (u j)| ≤ c} := by
            simp only [Set.setOf_and,Set.setOf_forall]
            exact (measurableSet_lt measurable_const (measurable_pi_apply _).abs).inter
              (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
                measurableSet_le (measurable_pi_apply _).abs measurable_const)
          exact Measurable.ite hcond (measurable_pi_apply _) measurable_const

        · have hall : ∀ᵐ ω ∂P, ∀ j ≤ k, B (grid m j) ω = Bm j ω := by
            have : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (k + 1), B (grid m j) ω = Bm j ω :=
              (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ => hBm_ae j
            filter_upwards [this] with ω hω j hj
            exact hω j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          filter_upwards [hall] with ω hω
          have he : ∀ j ≤ k, B (u j).1 ω = Bm j ω := fun j hj => by rw [hu j hj, hω j hj]
          simp only [Function.comp_apply, φ, Set.indicator, E, Set.mem_setOf_eq,he k le_rfl]
          have hu' : (∀ j < k, |B (u j).1 ω| ≤ c) ↔ (∀ j < k, |Bm j ω| ≤ c) :=
            forall_congr' fun j => forall_congr' fun hj => by rw [he j hj.le]
          simp only [hu']

      rcases hE_func with ⟨φ, hφ_meas, hφ_ae⟩
      have hind_Z : IndepFun Δ (fun ω => (E k).indicator (Bm k) ω) P := by
        have h1 : IndepFun Δ (φ ∘ (fun ω (t : Set.Iic tk) => B t ω)) P := by
          rw [hΔ_eq]
          exact hind_shift.comp (measurable_pi_apply d) hφ_meas
        exact h1.congr (Filter.EventuallyEq.refl _ _) hφ_ae.symm
      have hBm_int (r : ℕ) : Integrable (fun ω => (Bm k ω)^r) P :=
        (int_powB hB tk r).congr (by filter_upwards [hBm_ae k] with ω hω; rw [hω])
      let Z := fun ω => ((E k).indicator (Bm k) ω)^11
      have hZ : Integrable Z P := by
        refine ((hBm_int 11).indicator (hE_meas k)).congr (ae_of_all _ fun ω => ?_)
        by_cases hw : ω ∈ E k <;> simp [Z,hw]
      have hD : Integrable Δ P := by
        exact (show Integrable (B h) P by simpa using int_powB hB h 1).sub (by simpa using int_powB hB tk 1 : Integrable (B tk) P)
      have hind : IndepFun Z Δ P := hind_Z.symm.comp (measurable_id.pow_const 11) measurable_id
      have hprod : Integrable (fun ω => Z ω * Δ ω) P := hind.integrable_mul hZ hD
      have he : ∫ ω, Z ω * Δ ω ∂P = 0 := by
        change ∫ ω, (Z * Δ) ω ∂P = 0
        rw [hind.integral_mul_eq_mul_integral hZ.aestronglyMeasurable hD.aestronglyMeasurable,
          hΔ_law.integral_eq, integral_id_gaussianReal, mul_zero]
      have h_int_ge : ∫ ω in E k, (Bm k ω) ^ 12 ∂P ≤ ∫ ω in E k, (B h ω) ^ 12 ∂P := by
        rw [← integral_indicator (hE_meas k), ← integral_indicator (hE_meas k)]
        have hmono := integral_mono_ae (((hBm_int 12).indicator (hE_meas k)).add (hprod.const_mul 12))
          ((int_powB hB h 12).indicator (hE_meas k)) (by
            filter_upwards [hBm_ae k] with ω hω
            by_cases hw : ω ∈ E k
            · simp only [Pi.add_apply, indicator_of_mem hw,Z,Δ,show B tk ω = Bm k ω from hω]
              exact pow_tangent _ _
            · simp [Z,hw])
        simp only [Pi.add_apply] at hmono
        rw [integral_add ((hBm_int 12).indicator (hE_meas k)) (hprod.const_mul 12),
          integral_const_mul, he, mul_zero, add_zero] at hmono
        exact hmono

      have hc4_le : c ^ 12 * P.real (E k) ≤ ∫ ω in E k, (Bm k ω) ^ 12 ∂P := by
        have hBm4_int := hBm_int 12

        calc c ^ 12 * P.real (E k)
            = ∫ _ in E k, c ^ 12 ∂P := by simp [Measure.real, mul_comm]
          _ ≤ ∫ ω in E k, (Bm k ω) ^ 12 ∂P := by
              refine setIntegral_mono_on (integrableOn_const (by simp)) hBm4_int.integrableOn
                (hE_meas k) fun ω hω => ?_
              have hlt : c < |Bm k ω| := hω.1
              have : |Bm k ω| ^ 12 = (Bm k ω) ^ 12 := by
                exact Even.pow_abs (by decide : Even 12) _
              rw [← this]
              exact pow_le_pow_left₀ hc.le hlt.le 12
      exact hc4_le.trans h_int_ge
    have hBh4_int : Integrable (fun ω => (B h ω) ^ 12) P :=
      int_powB hB h 12

    have hsum_le : c ^ 12 * P.real (⋃ k ∈ Finset.range (N + 1), E k) ≤
        ∫ ω, (B h ω) ^ 12 ∂P := by
      rw [measureReal_biUnion_finset (fun i _ j _ hij => hE_disj hij) (fun k _ => hE_meas k),
        Finset.mul_sum]
      calc ∑ k ∈ Finset.range (N + 1), c ^ 12 * P.real (E k)
          ≤ ∑ k ∈ Finset.range (N + 1), ∫ ω in E k, (B h ω) ^ 12 ∂P :=
            Finset.sum_le_sum hstep
        _ = ∫ ω in ⋃ k ∈ Finset.range (N + 1), E k, (B h ω) ^ 12 ∂P := by
            rw [integral_biUnion_finset (Finset.range (N + 1)) (fun k _ => hE_meas k)
              (fun i _ j _ hij => hE_disj hij) (fun k _ => hBh4_int.integrableOn)]
        _ ≤ ∫ ω, (B h ω) ^ 12 ∂P :=
            setIntegral_le_integral hBh4_int (ae_of_all _ fun ω => by positivity)
    have hEq_real : P.real {ω | ∃ k ≤ N, c < |B (grid m k) ω|} =
        P.real (⋃ k ∈ Finset.range (N + 1), E k) :=
      (measureReal_congr hE_union).symm
    rw [hEq_real, le_div_iff₀ (by positivity)]
    calc P.real (⋃ k ∈ Finset.range (N + 1), E k) * c ^ 12
        = c ^ 12 * P.real (⋃ k ∈ Finset.range (N + 1), E k) := mul_comm _ _
      _ ≤ ∫ ω, (B h ω) ^ 12 ∂P := hsum_le
      _ = (h : ℝ) ^ 6 * C4 := by
          exact ((hB.hasLaw_eval h).integral_comp (f := fun x : ℝ => x^12) (by fun_prop)).trans
            (integral_pow_twelve_gaussianReal h)

  -- Pass to the monotone union over m : ℕ
  let S (m : ℕ) : Set Ω := {ω | ∃ k ≤ 2 ^ m, c < |B (grid m k) ω|}
  have hS_mono : Monotone S := by
    intro m₁ m₂ hle ω ⟨k, hk, hgt⟩
    refine ⟨k * 2 ^ (m₂ - m₁), ?_, ?_⟩
    · calc k * 2 ^ (m₂ - m₁) ≤ 2 ^ m₁ * 2 ^ (m₂ - m₁) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ (m₁ + (m₂ - m₁)) := (pow_add 2 m₁ (m₂ - m₁)).symm
        _ = 2 ^ m₂ := by rw [Nat.add_sub_of_le hle]
    · convert! hgt using 3
      ext
      change (↑(k * 2 ^ (m₂ - m₁)) : ℝ) * (h : ℝ) / 2 ^ m₂ = (k : ℝ) * (h : ℝ) / 2 ^ m₁
      push_cast
      have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ (m₂ - m₁) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp
  have hS_union_ae : (⋃ m, S m) =ᵐ[P] ({ω | ∃ s : ℝ≥0, s ≤ h ∧ c < |B s ω|} : Set Ω) := by
    filter_upwards [hB.cont] with ω hω
    change (ω ∈ ⋃ m, S m) = (∃ s : ℝ≥0, s ≤ h ∧ c < |B s ω|)
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, eq_iff_iff, S]
    constructor
    · rintro ⟨m, k, hk, hgt⟩
      exact ⟨grid m k, hgrid_le m k hk, hgt⟩
    · rintro ⟨s, hs, hgt⟩
      have hcont : Continuous (fun t : ℝ≥0 => |B t ω|) := continuous_abs.comp hω
      have hopen : IsOpen {t : ℝ≥0 | c < |B t ω|} := isOpen_lt continuous_const hcont
      rcases Metric.isOpen_iff.mp hopen s hgt with ⟨ε, hε, hball⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (h : ℝ) / (2 ^ m : ℝ) < ε := by
        have ht : Tendsto (fun m : ℕ => (h : ℝ) / (2 ^ m : ℝ)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        exact (ht.eventually (gt_mem_nhds hε)).exists
      set k := min (2 ^ m) ⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊
      refine ⟨m, k, min_le_left _ _, hball ?_⟩
      rw [Metric.mem_ball, NNReal.dist_eq]
      have hs_nn : 0 ≤ (s : ℝ) * (2 ^ m : ℝ) / (h : ℝ) := by positivity
      have hk_eq : k = ⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ := by
        apply min_eq_right
        apply Nat.floor_le_of_le
        rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ hh]
        have hs' : (s : ℝ) ≤ (h : ℝ) := hs
        rw [mul_comm (s : ℝ)]; gcongr
      rw [hk_eq]
      have hfl1 : (⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) ≤ (s : ℝ) * (2 ^ m : ℝ) / (h : ℝ) :=
        Nat.floor_le hs_nn
      have hfl2 : (s : ℝ) * (2 ^ m : ℝ) / (h : ℝ) < (⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hgrid_le_s : (grid m ⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) ≤ (s : ℝ) := by
        change (⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) * (h : ℝ) / (2 ^ m : ℝ) ≤ (s : ℝ)
        rw [div_le_iff₀ (by positivity)]
        have := (le_div_iff₀ hh).mp hfl1
        linarith
      have hgrid_gt : (s : ℝ) - (h : ℝ) / (2 ^ m : ℝ) <
          (grid m ⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) := by
        change (s : ℝ) - (h : ℝ) / (2 ^ m : ℝ) <
          (⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) * (h : ℝ) / (2 ^ m : ℝ)
        have hmul : (s : ℝ) * (2 ^ m : ℝ) < ((⌊(s : ℝ) * (2 ^ m : ℝ) / (h : ℝ)⌋₊ : ℝ) + 1) * (h : ℝ) :=
          (div_lt_iff₀ hh).mp hfl2
        rw [lt_div_iff₀ (by positivity)]
        have : ((s : ℝ) - (h : ℝ) / (2 ^ m : ℝ)) * (2 ^ m : ℝ) = (s : ℝ) * (2 ^ m : ℝ) - (h : ℝ) := by
          field_simp
        linarith
      rw [abs_lt]
      constructor <;> linarith
  rw [← measureReal_congr hS_union_ae]
  have htend : Tendsto (fun m => P.real (S m)) atTop (𝓝 (P.real (⋃ m, S m))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := P) hS_mono
    have hfin : P (⋃ m, S m) ≠ ⊤ := measure_ne_top P _
    exact (ENNReal.continuousAt_toReal hfin).tendsto.comp h1
  exact le_of_tendsto htend (Eventually.of_forall hgrid_bound)

lemma prob_sup_norm_gt_le {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P)
    {h : ℝ≥0} (hh : 0 < (h : ℝ)) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ c < ‖W s ω‖} ≤
      (n : ℝ) ^ 7 * (h : ℝ) ^ 6 * (∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 1)) / c ^ 12 := by
  have hsub : {ω | ∃ s : ℝ≥0, s ≤ h ∧ c < ‖W s ω‖} ⊆
      ⋃ i : Fin n, {ω | ∃ s : ℝ≥0, s ≤ h ∧ c / √(n : ℝ) < |W s ω i|} := by
    intro ω ⟨s, hs, hgt⟩
    rw [Set.mem_iUnion]
    by_contra hall
    push_neg at hall
    have hle : ‖W s ω‖ ^ 2 ≤ c ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖W s ω i‖ ^ 2
          ≤ ∑ _i : Fin n, (c / √(n : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs]
            have hi : |W s ω i| ≤ c / √(n : ℝ) := not_lt.mp fun hh => hall i ⟨s,hs,hh⟩
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (n : ℝ) * (c / √(n : ℝ)) ^ 2 := by simp
        _ = c ^ 2 := by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            rw [div_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne']
    have : c ^ 2 < ‖W s ω‖ ^ 2 := by nlinarith [norm_nonneg (W s ω)]
    linarith
  calc P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ c < ‖W s ω‖}
      ≤ P.real (⋃ i : Fin n, {ω | ∃ s : ℝ≥0, s ≤ h ∧ c / √(n : ℝ) < |W s ω i|}) :=
        measureReal_mono hsub
    _ ≤ ∑ i : Fin n, P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ c / √(n : ℝ) < |W s ω i|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (h : ℝ) ^ 6 * (∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 1)) / (c / √(n : ℝ)) ^ 12 := by
        apply Finset.sum_le_sum
        intro i _
        have hc' : 0 < c / √(n : ℝ) := by positivity
        exact prob_sup_abs_gt_le_1d (hW.1 i) hh hc'
    _ = (n : ℝ) ^ 7 * (h : ℝ) ^ 6 * (∫ x : ℝ, x ^ 12 ∂(gaussianReal 0 1)) / c ^ 12 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h4 : (c / √(n : ℝ)) ^ 12 = c ^ 12 / (n : ℝ) ^ 6 := by
          rw [div_pow, show (√(n : ℝ)) ^ 12 = ((√(n : ℝ)) ^ 2) ^ 6 by ring, Real.sq_sqrt hn_pos.le]

        rw [h4]
        field_simp [hn_pos.ne', hc.ne']

/-! Section 4: Rational exit delay, measurability of F, and Weak Markov -/

noncomputable def qExitDelay {n : ℕ} (η : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (γ : ℚ≥0 → EuclideanSpace ℝ (Fin n)) : ℝ≥0 :=
  sInf {s : ℝ≥0 | ∀ k : ℕ, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ s ∧
    η - 1 / ((k : ℝ) + 1) < Real.sqrt (‖p.1 + γ q‖ ^ 2 + (p.2 + (q : ℝ)) ^ 2)}

lemma qExitDelay_eq_exitDelay {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) (ω : Ω)
    (hcont : Continuous (W · ω)) :
    qExitDelay η p (fun q => W (q : ℝ≥0) ω) = exitDelay W 0 0 η p.1 p.2 ω := by
  unfold qExitDelay exitDelay
  let d : ℝ≥0 → ℝ := fun s => Real.sqrt (‖p.1 + W s ω‖ ^ 2 + (p.2 + (s : ℝ)) ^ 2)
  have hd_cont : Continuous d := by fun_prop
  have hd_eq : ∀ s : ℝ≥0, Real.sqrt (‖p.1 + W s ω - 0‖ ^ 2 + (p.2 + (s : ℝ) - 0) ^ 2) = d s := by
    intro s; simp [d]
  simp_rw [hd_eq]
  let S : Set ℝ≥0 := {s : ℝ≥0 | η ≤ d s}
  let Q : Set ℝ≥0 := {s : ℝ≥0 | ∀ k : ℕ, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ s ∧
    η - 1 / ((k : ℝ) + 1) < d (q : ℝ≥0)}
  have hS_ne : S.Nonempty := by
    refine ⟨⟨|p.2| + η, by positivity⟩, ?_⟩
    dsimp [S, d]
    calc η ≤ |p.2 + (|p.2| + η)| := by
          rw [abs_of_nonneg (by linarith [neg_abs_le p.2])]
          linarith [neg_abs_le p.2]
      _ = Real.sqrt ((p.2 + (|p.2| + η)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (‖p.1 + W ⟨|p.2| + η, by positivity⟩ ω‖ ^ 2 + (p.2 + (|p.2| + η)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          linarith [sq_nonneg ‖p.1 + W ⟨|p.2| + η, by positivity⟩ ω‖]
  have hS_sub_Q : S ⊆ Q := by
    intro s hs k
    have hlt : η - 1 / ((k : ℝ) + 1) < d s := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [show η ≤ d s from hs]
    have hopen : IsOpen {t : ℝ≥0 | η - 1 / ((k : ℝ) + 1) < d t} :=
      isOpen_lt continuous_const hd_cont
    rcases Metric.isOpen_iff.mp hopen s hlt with ⟨ε, hε, hball⟩
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from bot_le) with rfl | hs_pos
    · exact ⟨0, by simp, by simpa using hlt⟩
    · have hlo : max 0 ((s : ℝ) - ε) < (s : ℝ) := max_lt hs_pos (by linarith)
      obtain ⟨q_r, hq1, hq2⟩ := exists_rat_btwn hlo
      have hq_nn : (0 : ℚ) ≤ q_r := by
        have : (0 : ℝ) < (q_r : ℝ) := (le_max_left 0 ((s : ℝ) - ε)).trans_lt hq1
        exact_mod_cast this.le
      let q : ℚ≥0 := ⟨q_r, hq_nn⟩
      refine ⟨q, ?_, hball ?_⟩
      · change (q_r : ℝ) ≤ (s : ℝ); exact hq2.le
      · rw [Metric.mem_ball, NNReal.dist_eq]
        have h1 : (s : ℝ) - ε < (q_r : ℝ) := (le_max_right 0 ((s : ℝ) - ε)).trans_lt hq1
        change |(q_r : ℝ) - (s : ℝ)| < ε
        rw [abs_lt]; constructor <;> linarith
  have hQ_ne : Q.Nonempty := hS_ne.mono hS_sub_Q
  have hQ_lb : ∀ s ∈ Q, sInf S ≤ s := by
    intro s hs
    have hseq : ∀ k : ℕ, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ s ∧ η - 1 / ((k : ℝ) + 1) < d (q : ℝ≥0) := hs
    choose q hq_le hq_gt using hseq
    have hmem : ∀ k : ℕ, (q k : ℝ≥0) ∈ Icc (0 : ℝ≥0) s := fun k => ⟨bot_le, hq_le k⟩
    rcases isCompact_Icc.tendsto_subseq hmem with ⟨t, ht_mem, φ, hφ_mono, hφ_tend⟩
    have ht_S : t ∈ S := by
      have hd_tend : Tendsto (fun k => d (q (φ k) : ℝ≥0)) atTop (𝓝 (d t)) :=
        (hd_cont.tendsto t).comp hφ_tend
      have hlhs : Tendsto (fun k : ℕ => η - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 η) := by
        have hinv : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub hinv
      exact le_of_tendsto_of_tendsto hlhs hd_tend (Eventually.of_forall fun k => (hq_gt (φ k)).le)
    exact (csInf_le (OrderBot.bddBelow S) ht_S).trans ht_mem.2
  exact le_antisymm (csInf_le_csInf (OrderBot.bddBelow Q) hS_ne hS_sub_Q)
    (le_csInf hQ_ne hQ_lb)

lemma measurable_qExitDelay {n : ℕ} (η : ℝ) :
    Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
      qExitDelay η x.1 x.2) := by
  refine measurable_of_Iic fun r => ?_
  have hset : {x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) |
      qExitDelay η x.1 x.2 ≤ r} =
      ⋂ m : ℕ, ⋂ k : ℕ, ⋃ q : ℚ≥0,
        ({x | (q : ℝ) ≤ (r : ℝ) + 1 / ((m : ℝ) + 1)} ∩
         {x | η - 1 / ((k : ℝ) + 1) <
           Real.sqrt (‖x.1.1 + x.2 q‖ ^ 2 + (x.1.2 + (q : ℝ)) ^ 2)}) := by
    ext ⟨p, γ⟩
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    let Q : Set ℝ≥0 := {s : ℝ≥0 | ∀ k : ℕ, ∃ q : ℚ≥0, (q : ℝ≥0) ≤ s ∧
      η - 1 / ((k : ℝ) + 1) < Real.sqrt (‖p.1 + γ q‖ ^ 2 + (p.2 + (q : ℝ)) ^ 2)}
    have hQ_up : ∀ s₁ s₂ : ℝ≥0, s₁ ∈ Q → s₁ ≤ s₂ → s₂ ∈ Q := by
      intro s₁ s₂ hs₁ hle k
      rcases hs₁ k with ⟨q, hq, hgt⟩
      exact ⟨q, hq.trans hle, hgt⟩
    have hQ_ne : Q.Nonempty := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|p.2| + |η| + 1)
      refine ⟨(N : ℚ≥0), fun k => ⟨(N : ℚ≥0), le_rfl, ?_⟩⟩
      have h1 : η ≤ |p.2 + (N : ℝ)| := by
        rw [abs_of_nonneg (by linarith [neg_abs_le p.2, abs_nonneg η])]
        linarith [neg_abs_le p.2, le_abs_self η]
      have h2 : |p.2 + (N : ℝ)| ≤ Real.sqrt (‖p.1 + γ (N : ℚ≥0)‖ ^ 2 + (p.2 + (N : ℝ)) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        linarith [sq_nonneg ‖p.1 + γ (N : ℚ≥0)‖]
      have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simpa using (by linarith : η - 1 / ((k : ℝ) + 1) < _)
    constructor
    · intro hle m k
      have hlt : sInf Q < r + ⟨1 / ((m : ℝ) + 1), by positivity⟩ := by
        have hpos : (0 : ℝ≥0) < ⟨1 / ((m : ℝ) + 1), by positivity⟩ := by
          change (0 : ℝ) < 1 / ((m : ℝ) + 1); positivity
        exact hle.trans_lt (lt_add_of_pos_right r hpos)
      rcases exists_lt_of_csInf_lt hQ_ne hlt with ⟨s, hsQ, hs_lt⟩
      rcases hQ_up s (r + ⟨1 / ((m : ℝ) + 1), by positivity⟩) hsQ hs_lt.le k with ⟨q, hq_le, hgt⟩
      exact ⟨q, by exact_mod_cast hq_le, hgt⟩
    · intro hall
      by_contra hgt
      push_neg at hgt
      have hdiff : 0 < ((sInf Q : ℝ≥0) : ℝ) - (r : ℝ) := sub_pos.mpr hgt
      obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / ((m : ℝ) + 1) < ((sInf Q : ℝ≥0) : ℝ) - (r : ℝ) := by
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hdiff)).exists
      have hmem : r + ⟨1 / ((m : ℝ) + 1), by positivity⟩ ∈ Q := by
        intro k
        rcases hall m k with ⟨q, hq_le, hq_gt⟩
        exact ⟨q, by exact_mod_cast hq_le, hq_gt⟩
      have hcs : sInf Q ≤ r + ⟨1 / ((m : ℝ) + 1), by positivity⟩ :=
        csInf_le (OrderBot.bddBelow Q) hmem
      have hcs' : ((sInf Q : ℝ≥0) : ℝ) ≤ (r : ℝ) + 1 / ((m : ℝ) + 1) := hcs
      linarith
  change MeasurableSet {x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) | qExitDelay η x.1 x.2 ≤ r}
  rw [hset]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.const _
  · refine measurableSet_lt measurable_const ?_
    have hm1 : Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
        x.1.1 + x.2 q) :=
      (measurable_fst.comp measurable_fst).add ((measurable_pi_apply q).comp measurable_snd)
    have hm2 : Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
        x.1.2 + (q : ℝ)) :=
      (measurable_snd.comp measurable_fst).add measurable_const
    exact ((hm1.norm.pow_const 2).add (hm2.pow_const 2)).sqrt

noncomputable def approxRat (m : ℕ) (s : ℝ≥0) : ℚ≥0 :=
  ⟨(⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ : ℚ) / ((m : ℚ) + 1), by positivity⟩

lemma tendsto_approxRat (s : ℝ≥0) :
    Tendsto (fun m : ℕ => (approxRat m s : ℝ≥0)) atTop (𝓝 s) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun m hm => ?_⟩
  rw [NNReal.dist_eq]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfl1 : (⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ) ≤ (s : ℝ) * ((m : ℝ) + 1) :=
    Nat.floor_le (by positivity)
  have hfl2 : (s : ℝ) * ((m : ℝ) + 1) < (⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcoe : ((approxRat m s : ℝ≥0) : ℝ) = (⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1) := by
    change ((↑⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ / ((m : ℚ) + 1) : ℚ) : ℝ) = _
    push_cast
    rfl
  rw [hcoe, abs_lt]
  have hinv : 1 / ((m : ℝ) + 1) < ε := by
    have hle : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hle).trans_lt hN
  constructor
  · have : (s : ℝ) - 1 / ((m : ℝ) + 1) < (⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1) := by
      rw [lt_div_iff₀ hm1]
      have : ((s : ℝ) - 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = (s : ℝ) * ((m : ℝ) + 1) - 1 := by
        field_simp [hm1.ne']
      linarith
    linarith
  · have : (⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1) ≤ (s : ℝ) := by
      rw [div_le_iff₀ hm1]; linarith
    linarith
instance nnRatMeas : MeasurableSpace ℚ≥0 := ⊤
instance nnRatSingle : MeasurableSingletonClass ℚ≥0 := ⟨fun _ => trivial⟩
lemma measurable_approxRat (m : ℕ) : Measurable (approxRat m) := by
  have hfl : Measurable (fun s : ℝ≥0 => ⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊) :=
    Measurable.nat_floor ((NNReal.continuous_coe.measurable).mul_const _)
  have hcomp : approxRat m = (fun k : ℕ => (⟨(k : ℚ) / ((m : ℚ) + 1), by positivity⟩ : ℚ≥0)) ∘
      (fun s : ℝ≥0 => ⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp hfl

noncomputable def qExitPoint {n : ℕ} (η : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (γ : ℚ≥0 → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℝ :=
  let s := qExitDelay η p γ
  let w : EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)) fun i : Fin n =>
      EReal.toReal (liminf (fun m : ℕ => ((γ (approxRat m s) i : ℝ) : EReal)) atTop)
  (p.1 + w, p.2 + (s : ℝ))

lemma measurable_qExitPoint {n : ℕ} (η : ℝ) :
    Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
      qExitPoint η x.1 x.2) := by
  have hs : Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
      qExitDelay η x.1 x.2) := measurable_qExitDelay η
  have hcoord : ∀ (m : ℕ) (i : Fin n),
      Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
        ((x.2 (approxRat m (qExitDelay η x.1 x.2)) i : ℝ) : EReal)) := by
    intro m i
    have hpair : Measurable (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
        x.2 (approxRat m (qExitDelay η x.1 x.2)) i) := by
      refine measurable_of_isOpen fun U hU => ?_
      have hpre : (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) =>
          x.2 (approxRat m (qExitDelay η x.1 x.2)) i) ⁻¹' U =
          ⋃ q : ℚ≥0, ({x | approxRat m (qExitDelay η x.1 x.2) = q} ∩ {x | x.2 q i ∈ U}) := by
        ext x; simp
      rw [hpre]
      refine MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
      · exact ((measurable_approxRat m).comp hs) (measurableSet_singleton q)
      · exact ((EuclideanSpace.proj i).continuous.measurable.comp
          ((measurable_pi_apply q).comp measurable_snd)) hU.measurableSet
    exact continuous_coe_real_ereal.measurable.comp hpair
  refine Measurable.prodMk ?_ ?_
  · refine (measurable_fst.comp measurable_fst).add ?_
    refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_lambda _ fun i => ?_)
    exact measurable_ereal_toReal.comp (Measurable.liminf fun m => hcoord m i)
  · exact (measurable_snd.comp measurable_fst).add (NNReal.continuous_coe.measurable.comp hs)

lemma qExitPoint_eq_exitPoint {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) (ω : Ω)
    (hcont : Continuous (W · ω)) :
    qExitPoint η p (fun q => W (q : ℝ≥0) ω) =
      (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω, p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) := by
  unfold qExitPoint
  have hs : qExitDelay η p (fun q => W (q : ℝ≥0) ω) = exitDelay W 0 0 η p.1 p.2 ω :=
    qExitDelay_eq_exitDelay W hη p ω hcont
  rw [hs]
  dsimp only
  apply Prod.ext
  · apply congrArg (p.1 + ·)
    ext i

    change EReal.toReal (liminf (fun m : ℕ => ((W (approxRat m (exitDelay W 0 0 η p.1 p.2 ω)) ω i : ℝ) : EReal)) atTop) =
      W (exitDelay W 0 0 η p.1 p.2 ω) ω i
    have htend_real : Tendsto (fun m : ℕ => W (approxRat m (exitDelay W 0 0 η p.1 p.2 ω)) ω i)
        atTop (𝓝 (W (exitDelay W 0 0 η p.1 p.2 ω) ω i)) :=
      (((EuclideanSpace.proj i).continuous.comp hcont).tendsto _).comp (tendsto_approxRat _)
    have htend_ereal : Tendsto (fun m : ℕ => ((W (approxRat m (exitDelay W 0 0 η p.1 p.2 ω)) ω i : ℝ) : EReal))
        atTop (𝓝 ((W (exitDelay W 0 0 η p.1 p.2 ω) ω i : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp htend_real
    rw [htend_ereal.liminf_eq, EReal.toReal_coe]
  · rfl
lemma exitPoint_mem_sphere {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) < η)
    {ω : Ω} (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) :
    Real.sqrt (‖p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω‖ ^ 2 +
      (p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) ^ 2) = η := by
  let d : ℝ≥0 → ℝ := fun s => Real.sqrt (‖p.1 + W s ω‖ ^ 2 + (p.2 + (s : ℝ)) ^ 2)
  have hd_cont : Continuous d := by fun_prop
  have hd0 : d 0 < η := by simpa [d, h0] using hp
  let S : Set ℝ≥0 := {s : ℝ≥0 | η ≤ d s}
  have hS_closed : IsClosed S := isClosed_le continuous_const hd_cont
  have hS_ne : S.Nonempty := by
    refine ⟨⟨|p.2| + η, by positivity⟩, ?_⟩
    dsimp [S, d]
    calc η ≤ |p.2 + (|p.2| + η)| := by
          rw [abs_of_nonneg (by linarith [neg_abs_le p.2])]
          linarith [neg_abs_le p.2]
      _ = Real.sqrt ((p.2 + (|p.2| + η)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (‖p.1 + W ⟨|p.2| + η, by positivity⟩ ω‖ ^ 2 + (p.2 + (|p.2| + η)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          linarith [sq_nonneg ‖p.1 + W ⟨|p.2| + η, by positivity⟩ ω‖]
  have hs_eq : exitDelay W 0 0 η p.1 p.2 ω = sInf S := by
    unfold exitDelay; congr 1; ext s; simp [S, d]
  rw [hs_eq]
  have hmem : sInf S ∈ S := hS_closed.csInf_mem hS_ne (OrderBot.bddBelow S)
  have hge : η ≤ d (sInf S) := hmem
  have hpos : 0 < sInf S := by
    by_contra hle
    have hz : sInf S = 0 := le_antisymm (not_lt.mp hle) bot_le
    rw [hz] at hge
    linarith
  have hle : d (sInf S) ≤ η := by
    by_contra hgt
    push_neg at hgt
    have hopen : IsOpen {s : ℝ≥0 | η < d s} := isOpen_lt continuous_const hd_cont
    rcases Metric.isOpen_iff.mp hopen (sInf S) hgt with ⟨ε, hε, hball⟩
    set t : ℝ≥0 := ⟨max 0 (((sInf S : ℝ≥0) : ℝ) - ε / 2), le_max_left _ _⟩
    have ht_lt : t < sInf S := by
      change max 0 (((sInf S : ℝ≥0) : ℝ) - ε / 2) < ((sInf S : ℝ≥0) : ℝ)
      exact max_lt hpos (by linarith)
    have ht_ball : t ∈ Metric.ball (sInf S) ε := by
      rw [Metric.mem_ball, NNReal.dist_eq]
      change |max 0 (((sInf S : ℝ≥0) : ℝ) - ε / 2) - ((sInf S : ℝ≥0) : ℝ)| < ε
      rw [abs_lt]
      constructor
      · linarith [le_max_right 0 (((sInf S : ℝ≥0) : ℝ) - ε / 2)]
      · have : max 0 (((sInf S : ℝ≥0) : ℝ) - ε / 2) ≤ ((sInf S : ℝ≥0) : ℝ) :=
          max_le (NNReal.coe_nonneg _) (by linarith)
        linarith
    have ht_S : t ∈ S := by
      change η ≤ d t
      exact le_of_lt (hball ht_ball)
    exact not_le_of_gt ht_lt (csInf_le (OrderBot.bddBelow S) ht_S)
  exact le_antisymm hle hge

lemma exists_bound_on_sphere {n : ℕ} {η : ℝ} (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContinuousOn f {p : EuclideanSpace ℝ (Fin n) × ℝ |
      Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η → |f p| ≤ M := by
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}
  have hS_closed : IsClosed S :=
    isClosed_eq (((continuous_norm.comp continuous_fst).pow 2).add (continuous_snd.pow 2)).sqrt
      continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)]
    refine ⟨η, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p.1‖ ^ 2 + p.2 ^ 2 = η ^ 2 := by
      have := congrArg (· ^ 2) hp
      rwa [Real.sq_sqrt (by positivity)] at this
    have h1 : ‖p.1‖ ≤ η := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    have h2 : |p.2| ≤ η := by
      have : p.2 ^ 2 ≤ η ^ 2 := by linarith [sq_nonneg ‖p.1‖]
      nlinarith [abs_nonneg p.2, sq_abs p.2]
    exact max_le h1 (by simpa [Real.norm_eq_abs] using h2)
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
  have hp_le : |f p| ≤ M := by simpa [Real.norm_eq_abs] using hM p hp
  exact hp_le.trans (le_max_left _ _)

/-- Measurable bounded version of f equal to f on the sphere S and 0 outside. -/
lemma measurable_indicator_sphere {n : ℕ} (η : ℝ) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContinuousOn f {p : EuclideanSpace ℝ (Fin n) × ℝ |
      Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}) :
    Measurable ({p : EuclideanSpace ℝ (Fin n) × ℝ |
      Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}.indicator f) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}
  have hS_closed : IsClosed S :=
    isClosed_eq (((continuous_norm.comp continuous_fst).pow 2).add (continuous_snd.pow 2)).sqrt
      continuous_const
  have heq : S.indicator f = Set.piecewise S f (0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := by
    ext p; by_cases hp : p ∈ S <;> simp [Set.piecewise, hp]
  rw [heq]
  exact hf.measurable_piecewise continuous_zero.continuousOn hS_closed.measurableSet

set_option maxHeartbeats 1800000 in
/-- Weak Markov identity with truncated F and L^12 tail bound. -/
lemma weak_markov_F_trunc {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P)
    {η : ℝ} (hη : 0 < η) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContinuousOn f {p : EuclideanSpace ℝ (Fin n) × ℝ |
      Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η})
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ p, Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η → |f p| ≤ M)
    (F_trunc : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hF_trunc_eq : ∀ p, Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) < 3 * η / 4 →
      F_trunc p = F P W 0 0 η f p)
    (hF_trunc_le : ∀ p, |F_trunc p| ≤ M)
    (hF_trunc_meas : Measurable F_trunc)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : Real.sqrt (‖x‖ ^ 2 + t ^ 2) ≤ η / 2)
    {h : ℝ≥0} (hh_pos : 0 < (h : ℝ)) (hh_le : (h : ℝ) ≤ η / 8) :
    |F P W 0 0 η f (x, t) - ∫ ω, F_trunc (x + W h ω, t + (h : ℝ)) ∂P| ≤
      2 * M * P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ η / 8 < ‖W s ω‖} := by
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}
  let fS : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := S.indicator f
  have hfS_meas : Measurable fS := measurable_indicator_sphere η hf
  have hfS_le : ∀ p, |fS p| ≤ M := by
    intro p
    by_cases hp : p ∈ S
    · simp only [fS, Set.indicator_of_mem hp]; exact hM p hp
    · simp [fS, Set.indicator_of_notMem hp, hM_nn]
  let Φ_exit : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun z => fS (qExitPoint η z.1 z.2)
  have hΦ_meas : Measurable Φ_exit := hfS_meas.comp (measurable_qExitPoint η)
  have hΦ_le : ∀ z, |Φ_exit z| ≤ M := fun z => hfS_le _
  let μ_rat : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin n)) :=
    P.map (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω)
  have hW_rat_meas : AEMeasurable (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω) P :=
    aemeasurable_pi_iff.mpr fun q => IsStdBrownian.aemeasurable_eval hW q
  have hF_eq_rat : ∀ p, Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) < η →
      F P W 0 0 η f p = ∫ γ, Φ_exit (p, γ) ∂μ_rat := by
    intro p hp
    unfold F
    have hae : ∀ᵐ ω ∂P,
        f (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω, p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) =
        Φ_exit (p, fun q => W (q : ℝ≥0) ω) := by
      filter_upwards [IsStdBrownian.ae_continuous hW, IsStdBrownian.ae_eval_zero hW] with ω hcont h0
      have hmem : (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω,
          p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) ∈ S :=
        exitPoint_mem_sphere W hη hp hcont h0
      dsimp [Φ_exit, fS]
      rw [qExitPoint_eq_exitPoint W hη p ω hcont, Set.indicator_of_mem hmem]
    rw [integral_congr_ae hae]
    have hmeas_g : Measurable (fun γ => Φ_exit (p, γ)) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    exact (integral_map hW_rat_meas hmeas_g.aestronglyMeasurable).symm
  -- Define measurable good event A using rational times ≤ h and h itself
  have heval_past : ∀ s : Set.Iic h, Measurable (fun γ : Set.Iic h → EuclideanSpace ℝ (Fin n) => γ s) :=
    fun s => measurable_pi_apply s
  let A_path : Set (Set.Iic h → EuclideanSpace ℝ (Fin n)) :=
    {γ | ‖γ ⟨h, Set.mem_Iic.mpr le_rfl⟩‖ ≤ η / 8 ∧ ∀ q : ℚ≥0, ∀ hq : (q : ℝ≥0) ≤ h, ‖γ ⟨(q : ℝ≥0), Set.mem_Iic.mpr hq⟩‖ ≤ η / 8}
  have hA_path_meas : MeasurableSet A_path := by
    have : A_path = {γ : Set.Iic h → EuclideanSpace ℝ (Fin n) | ‖γ ⟨h, Set.mem_Iic.mpr le_rfl⟩‖ ≤ η / 8} ∩
        ⋂ q : ℚ≥0, ⋂ hq : (q : ℝ≥0) ≤ h,
        {γ : Set.Iic h → EuclideanSpace ℝ (Fin n) | ‖γ ⟨(q : ℝ≥0), Set.mem_Iic.mpr hq⟩‖ ≤ η / 8} := by
      ext γ; simp [A_path]
    rw [this]
    refine MeasurableSet.inter (measurableSet_le (heval_past ⟨h, Set.mem_Iic.mpr le_rfl⟩).norm measurable_const) ?_
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq => ?_
    exact measurableSet_le (heval_past ⟨(q : ℝ≥0), Set.mem_Iic.mpr hq⟩).norm measurable_const
  let past : Ω → (Set.Iic h → EuclideanSpace ℝ (Fin n)) := fun ω s => W s.1 ω
  let fut : Ω → (ℚ≥0 → EuclideanSpace ℝ (Fin n)) := fun ω q => W (h + (q : ℝ≥0)) ω - W h ω
  have hpast_meas : AEMeasurable past P :=
    (measurable_pi_lambda (fun g : ℝ≥0 → EuclideanSpace ℝ (Fin n) => fun s : Set.Iic h => g s.1)
      (fun s => measurable_pi_apply s.1)).comp_aemeasurable
        (path_meas (IsStdBrownian.aemeasurable_eval hW) (IsStdBrownian.ae_continuous hW))
  have hfut_meas : AEMeasurable fut P :=
    aemeasurable_pi_iff.mpr fun q =>
      (IsStdBrownian.aemeasurable_eval hW (h + q)).sub (IsStdBrownian.aemeasurable_eval hW h)
  have hind : IndepFun fut past P := by
    have hsh := IsStdBrownian.indepFun_shift hW h
    have hres : Measurable (fun (g : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (q : ℚ≥0) => g (q : ℝ≥0)) :=
      measurable_pi_lambda _ fun q => measurable_pi_apply (q : ℝ≥0)
    exact hsh.comp hres measurable_id
  have hfut_law : P.map fut = μ_rat := IsStdBrownian.map_rat_eq (IsStdBrownian.shift hW h) hW
  -- On past ω ∈ A_path (and continuous W), exitDelay = h + exitDelay(W_shift h)
  let A_set : Set Ω := past ⁻¹' A_path
  have hA_ae_eq : A_set =ᵐ[P] ({ω | ∀ s : ℝ≥0, s ≤ h → ‖W s ω‖ ≤ η / 8} : Set Ω) := by
    filter_upwards [IsStdBrownian.ae_continuous hW] with ω hcont
    simp only [A_set, A_path, past, Set.mem_preimage, Set.mem_setOf_eq, eq_iff_iff]
    constructor
    · rintro ⟨_, hall⟩ s hs
      by_contra hgt
      push_neg at hgt
      have hopen : IsOpen {u : ℝ≥0 | η / 8 < ‖W u ω‖} :=
        isOpen_lt continuous_const (continuous_norm.comp hcont)
      rcases Metric.isOpen_iff.mp hopen s hgt with ⟨ε, hε, hball⟩
      rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from bot_le) with rfl | hs_pos
      · have hzz := hall 0 (by simp)
        simp only [NNRat.cast_zero] at hzz
        linarith only [hzz,hgt]
      · have hlo : max 0 ((s : ℝ) - ε) < (s : ℝ) := max_lt hs_pos (by linarith)
        obtain ⟨q_r, hq1, hq2⟩ := exists_rat_btwn hlo
        have hq_nn : (0 : ℚ) ≤ q_r := by
          have : (0 : ℝ) < (q_r : ℝ) := (le_max_left 0 ((s : ℝ) - ε)).trans_lt hq1
          exact_mod_cast this.le
        let q : ℚ≥0 := ⟨q_r, hq_nn⟩
        have hq_le_s : (q : ℝ≥0) ≤ s := by change (q_r : ℝ) ≤ (s : ℝ); exact hq2.le
        have hq_gt : η / 8 < ‖W (q : ℝ≥0) ω‖ := hball (by
          rw [Metric.mem_ball, NNReal.dist_eq]
          have h1 : (s : ℝ) - ε < (q_r : ℝ) := (le_max_right 0 ((s : ℝ) - ε)).trans_lt hq1
          change |(q_r : ℝ) - (s : ℝ)| < ε
          rw [abs_lt]; constructor <;> linarith)
        linarith [hall q (hq_le_s.trans hs)]
    · intro hall
      exact ⟨hall h le_rfl, fun q hq => hall (q : ℝ≥0) hq⟩
  -- Main identity on A_set via independence + Fubini
  have h_ind_eq :
      ∫ ω, (if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0) ∂P =
      ∫ ω, (if past ω ∈ A_path then F_trunc (x + W h ω, t + (h : ℝ)) else 0) ∂P := by
    let ψ : (Set.Iic h → EuclideanSpace ℝ (Fin n)) × (ℚ≥0 → EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun z => if z.1 ∈ A_path then Φ_exit ((x + z.1 ⟨h, Set.mem_Iic.mpr le_rfl⟩, t + (h : ℝ)), z.2) else 0
    have hψ_meas : Measurable ψ := by
      refine Measurable.ite (hA_path_meas.preimage measurable_fst) ?_ measurable_const
      refine hΦ_meas.comp (Measurable.prodMk ?_ measurable_snd)
      exact (measurable_const.add ((heval_past ⟨h, Set.mem_Iic.mpr le_rfl⟩).comp measurable_fst)).prodMk
        measurable_const
    have hψ_int : Integrable ψ ((P.map past).prod (P.map fut)) := by
      haveI : IsProbabilityMeasure (P.map past) := Measure.isProbabilityMeasure_map hpast_meas
      haveI : IsProbabilityMeasure (P.map fut) := Measure.isProbabilityMeasure_map hfut_meas
      refine Integrable.of_bound hψ_meas.aestronglyMeasurable M (ae_of_all _ fun z => ?_)
      dsimp [ψ]
      split_ifs
      · simpa [Real.norm_eq_abs] using hΦ_le _
      · simpa using hM_nn
    have hmap_prod : P.map (fun ω => (past ω, fut ω)) = (P.map past).prod (P.map fut) :=
      (indepFun_iff_map_prod_eq_prod_map_map hpast_meas hfut_meas).mp hind.symm
    have hlhs : ∫ ω, (if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0) ∂P =
        ∫ z, ψ z ∂((P.map past).prod (P.map fut)) := by
      rw [← hmap_prod, integral_map (hpast_meas.prodMk hfut_meas) hψ_meas.aestronglyMeasurable]

    rw [hlhs, integral_prod ψ hψ_int, hfut_law]
    haveI : IsProbabilityMeasure μ_rat := Measure.isProbabilityMeasure_map hW_rat_meas
    have hinner : ∀ γ_p : Set.Iic h → EuclideanSpace ℝ (Fin n),
        ∫ γ_f, ψ (γ_p, γ_f) ∂μ_rat =
        if γ_p ∈ A_path then F_trunc (x + γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩, t + (h : ℝ)) else 0 := by
      intro γ_p
      dsimp [ψ]
      by_cases hmem : γ_p ∈ A_path
      · simp only [if_pos hmem]
        have hnorm_le : ‖γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩‖ ≤ η / 8 := hmem.1
        have hrad : Real.sqrt (‖x + γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩‖ ^ 2 + (t + (h : ℝ)) ^ 2) < 3 * η / 4 := by
          have hx2 := (Real.sqrt_le_iff.mp hxt).2
          have hu := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          have hv := pow_le_pow_left₀ hh_pos.le hh_le 2
          have hw := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩)) 2
          rw [Real.sqrt_lt' (by positivity)]
          linarith only [hx2,hu,hv,hw,sq_pos_of_pos hη,
            sq_nonneg (‖x‖ - 2 * ‖γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩‖), sq_nonneg (t - 2 * (h : ℝ))]

        rw [hF_trunc_eq (x + γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩,t+(h:ℝ)) hrad]
        exact (hF_eq_rat (x + γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩,t+(h:ℝ)) (hrad.trans (by linarith only [hη]))).symm
      · simp only [if_neg hmem, integral_zero]
    simp_rw [hinner]
    have hmeas_r : Measurable (fun γ_p : Set.Iic h → EuclideanSpace ℝ (Fin n) =>
        if γ_p ∈ A_path then F_trunc (x + γ_p ⟨h, Set.mem_Iic.mpr le_rfl⟩, t + (h : ℝ)) else 0) :=
      Measurable.ite hA_path_meas
        (hF_trunc_meas.comp ((measurable_const.add (heval_past ⟨h, Set.mem_Iic.mpr le_rfl⟩)).prodMk
          measurable_const))
        measurable_const
    exact integral_map hpast_meas hmeas_r.aestronglyMeasurable
  -- Now compare F P W 0 0 η f (x, t) and ∫ F_trunc (x + W h ω, t + h)
  have hae_match : ∀ᵐ ω ∂P,
      past ω ∈ A_path →
      f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) =
      Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) := by
    filter_upwards [IsStdBrownian.ae_continuous hW, IsStdBrownian.ae_eval_zero hW, hA_ae_eq] with ω hcont h0 hA_iff hmem
    have hall : ∀ s : ℝ≥0, s ≤ h → ‖W s ω‖ ≤ η / 8 := hA_iff.mp hmem
    -- Show exitDelay W 0 0 η x t ω = h + exitDelay (W_shift h) 0 0 η (x + W h ω) (t + h) ω
    have hstay : ∀ s : ℝ≥0, s ≤ h →
        Real.sqrt (‖x + W s ω‖ ^ 2 + (t + (s : ℝ)) ^ 2) < η := by
      intro s hs
      have hws : ‖W s ω‖ ≤ η / 8 := hall s hs
      have hs_le : (s : ℝ) ≤ η / 8 := (NNReal.coe_le_coe.mpr hs).trans hh_le
      have h1 : ‖x + W s ω‖ ≤ ‖x‖ + η / 8 := (norm_add_le _ _).trans (by linarith)
      have h2 : |t + (s : ℝ)| ≤ |t| + η / 8 := by
        calc |t + (s : ℝ)| ≤ |t| + |(s : ℝ)| := abs_add_le _ _
          _ = |t| + (s : ℝ) := by rw [abs_of_nonneg (show (0 : ℝ) ≤ s from s.2)]
          _ ≤ |t| + η / 8 := by linarith
      have hx_le : ‖x‖ ≤ η / 2 := by
        have := Real.le_sqrt_of_sq_le (show ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + t ^ 2 by linarith [sq_nonneg t])
        linarith [Real.sqrt_sq (norm_nonneg x)]
      have ht_le : |t| ≤ η / 2 := by
        have := Real.le_sqrt_of_sq_le (show |t| ^ 2 ≤ ‖x‖ ^ 2 + t ^ 2 by rw [sq_abs]; linarith [sq_nonneg ‖x‖])
        linarith [Real.sqrt_sq (abs_nonneg t)]
      rw [Real.sqrt_lt' hη]
      have hsq1 : ‖x + W s ω‖ ^ 2 ≤ (‖x‖ + η / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq2 : (t + (s : ℝ)) ^ 2 ≤ (|t| + η / 8) ^ 2 := by
        rw [← sq_abs (t + (s : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hxt_sq := (Real.sqrt_le_iff.mp hxt).2
      linarith only [hsq1,hsq2,hxt_sq,sq_abs t,sq_pos_of_pos hη,
        mul_le_mul_of_nonneg_right hx_le hη.le,mul_le_mul_of_nonneg_right ht_le hη.le]

    let Wsh : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun u ω' => W (h + u) ω' - W h ω'
    have hdelay_eq : exitDelay W 0 0 η x t ω =
        h + exitDelay Wsh 0 0 η (x + W h ω) (t + (h : ℝ)) ω := by
      unfold exitDelay
      let S1 : Set ℝ≥0 := {s : ℝ≥0 | η ≤ Real.sqrt (‖x + W s ω - 0‖ ^ 2 + (t + (s : ℝ) - 0) ^ 2)}
      let S2 : Set ℝ≥0 := {u : ℝ≥0 | η ≤ Real.sqrt (‖(x + W h ω) + Wsh u ω - 0‖ ^ 2 +
        ((t + (h : ℝ)) + (u : ℝ) - 0) ^ 2)}
      have hS1_eq : S1 = (fun u : ℝ≥0 => h + u) '' S2 := by
        ext s
        simp only [S1, S2, Wsh, Set.mem_setOf_eq, Set.mem_image, sub_zero]
        constructor
        · intro hs
          have hlt : h < s := by
            by_contra hle
            linarith [hstay s (not_lt.mp hle)]
          refine ⟨s - h, ?_, add_tsub_cancel_of_le hlt.le⟩
          have hadd : h + (s - h) = s := add_tsub_cancel_of_le hlt.le
          have h1 : x + W h ω + (W (h + (s - h)) ω - W h ω) = x + W s ω := by
            rw [hadd]; abel
          have h2 : t + (h : ℝ) + ((s - h : ℝ≥0) : ℝ) = t + (s : ℝ) := by
            have : (h : ℝ) + ((s - h : ℝ≥0) : ℝ) = (s : ℝ) := by exact_mod_cast hadd
            linarith
          rwa [h1, h2]
        · rintro ⟨u, hu, rfl⟩
          have h1 : x + W h ω + (W (h + u) ω - W h ω) = x + W (h + u) ω := by abel
          have h2 : t + (h : ℝ) + (u : ℝ) = t + ((h + u : ℝ≥0) : ℝ) := by
            push_cast; ring
          rwa [h1, h2] at hu
      have hS2_ne : S2.Nonempty := by
        refine ⟨⟨|t + (h : ℝ)| + η, by positivity⟩, ?_⟩
        dsimp [S2]
        simp only [sub_zero]
        calc η ≤ |(t + (h : ℝ)) + (|t + (h : ℝ)| + η)| := by
              rw [abs_of_nonneg (by linarith [neg_abs_le (t + (h : ℝ))])]
              linarith [neg_abs_le (t + (h : ℝ))]
          _ = Real.sqrt (((t + (h : ℝ)) + (|t + (h : ℝ)| + η)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      change sInf S1 = h + sInf S2
      rw [hS1_eq]
      exact (Monotone.map_csInf_of_continuousAt (f := fun u : ℝ≥0 => h + u)
        (continuous_const.add continuous_id).continuousAt
        (fun a b hab => add_le_add_right hab h) hS2_ne (OrderBot.bddBelow S2)).symm
    have hWsh_cont : Continuous (Wsh · ω) := by
      dsimp [Wsh]
      exact (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
    have hWsh_0 : Wsh 0 ω = 0 := by simp [Wsh]
    have hmem_S : (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) ∈ S :=
      exitPoint_mem_sphere W hη (p := (x, t)) (by dsimp; linarith only [hxt,hη]) hcont h0
    dsimp [Φ_exit, fS]
    rw [show fut ω = fun q : ℚ≥0 => Wsh (q : ℝ≥0) ω from rfl,
      qExitPoint_eq_exitPoint Wsh hη (x + W h ω, t + (h : ℝ)) ω hWsh_cont]
    have hpt_eq : (x + W h ω + Wsh (exitDelay Wsh 0 0 η (x + W h ω) (t + (h : ℝ)) ω) ω,
        t + (h : ℝ) + (exitDelay Wsh 0 0 η (x + W h ω) (t + (h : ℝ)) ω : ℝ)) =
        (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) := by
      rw [hdelay_eq]
      ext
      · simp [Wsh, add_assoc]
      · push_cast; ring
    rw [hpt_eq, Set.indicator_of_mem hmem_S]
  -- Combine on A_set and A_setᶜ
  have hf_int : Integrable (fun ω =>
      f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ))) P := by
    have hae : (fun ω => f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ))) =ᵐ[P]
        fun ω => Φ_exit ((x, t), fun q => W (q : ℝ≥0) ω) := by
      filter_upwards [IsStdBrownian.ae_continuous hW, IsStdBrownian.ae_eval_zero hW] with ω hcont h0
      have hmem : (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) ∈ S :=
        exitPoint_mem_sphere W hη (p := (x, t)) (by dsimp; linarith only [hxt,hη]) hcont h0
      dsimp [Φ_exit, fS]
      rw [qExitPoint_eq_exitPoint W hη (x, t) ω hcont, Set.indicator_of_mem hmem]
    refine Integrable.of_bound
      (((hΦ_meas.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable
        hW_rat_meas).aestronglyMeasurable.congr hae.symm) M ?_
    filter_upwards [hae] with ω hω
    rw [hω]; simpa [Real.norm_eq_abs] using hΦ_le _
  have hFt_int : Integrable (fun ω => F_trunc (x + W h ω, t + (h : ℝ))) P :=
    Integrable.of_bound
      (hF_trunc_meas.comp_aemeasurable
        ((aemeasurable_const.add (IsStdBrownian.aemeasurable_eval hW h)).prodMk aemeasurable_const)).aestronglyMeasurable
      M (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hF_trunc_le _)
  have hA_int1 : Integrable (fun ω =>
      if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0) P := by
    refine Integrable.of_bound ?_ M (ae_of_all _ fun ω => ?_)
    · exact ((Measurable.ite (hA_path_meas.preimage measurable_fst)
        (hΦ_meas.comp ((measurable_const.add ((heval_past ⟨h, Set.mem_Iic.mpr le_rfl⟩).comp measurable_fst)).prodMk
          measurable_const |>.prodMk measurable_snd))
        measurable_const).comp_aemeasurable (hpast_meas.prodMk hfut_meas)).aestronglyMeasurable
    · split_ifs
      · simpa [Real.norm_eq_abs] using hΦ_le _
      · simpa using hM_nn
  have hA_int2 : Integrable (fun ω =>
      if past ω ∈ A_path then F_trunc (x + W h ω, t + (h : ℝ)) else 0) P := by
    refine Integrable.of_bound ?_ M (ae_of_all _ fun ω => ?_)
    · exact ((Measurable.ite hA_path_meas
        (hF_trunc_meas.comp ((measurable_const.add (heval_past ⟨h, Set.mem_Iic.mpr le_rfl⟩)).prodMk
          measurable_const))
        measurable_const).comp_aemeasurable hpast_meas).aestronglyMeasurable
    · split_ifs
      · simpa [Real.norm_eq_abs] using hF_trunc_le _
      · simpa using hM_nn
  unfold F
  have hsub_eq : (∫ ω, f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) ∂P) -
      (∫ ω, F_trunc (x + W h ω, t + (h : ℝ)) ∂P) =
      ∫ ω, ((f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) -
        (if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0)) -
        (F_trunc (x + W h ω, t + (h : ℝ)) -
        (if past ω ∈ A_path then F_trunc (x + W h ω, t + (h : ℝ)) else 0))) ∂P := by
    have he := integral_sub (hf_int.sub hA_int1) (hFt_int.sub hA_int2)
    simp only [Pi.sub_apply] at he
    rw [he, integral_sub hf_int hA_int1, integral_sub hFt_int hA_int2, h_ind_eq]
    ring

  rw [hsub_eq]
  have hbad_ae : A_setᶜ =ᵐ[P] ({ω | ∃ s : ℝ≥0, s ≤ h ∧ η / 8 < ‖W s ω‖} : Set Ω) := by
    filter_upwards [hA_ae_eq] with ω hω
    change (¬A_set ω) = (∃ s : ℝ≥0, s ≤ h ∧ η / 8 < ‖W s ω‖)
    rw [hω]
    change (¬∀ s : ℝ≥0, s ≤ h → ‖W s ω‖ ≤ η/8) = _
    simp

  have hdom : ∀ᵐ ω ∂P,
      ‖(f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) -
        (if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0)) -
        (F_trunc (x + W h ω, t + (h : ℝ)) -
        (if past ω ∈ A_path then F_trunc (x + W h ω, t + (h : ℝ)) else 0))‖ ≤
      A_setᶜ.indicator (fun _ => 2 * M) ω := by
    filter_upwards [hae_match, IsStdBrownian.ae_continuous hW, IsStdBrownian.ae_eval_zero hW] with ω hmatch hcont h0
    by_cases hmem : past ω ∈ A_path
    · rw [if_pos hmem, if_pos hmem, hmatch hmem, sub_self, sub_self, sub_self, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · have hmemc : ω ∈ A_setᶜ := hmem
      rw [if_neg hmem, if_neg hmem, sub_zero, sub_zero, Set.indicator_of_mem hmemc, Real.norm_eq_abs]
      have hf_le : |f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ))| ≤ M :=
        hM _ (exitPoint_mem_sphere W hη (p := (x, t)) (by dsimp; linarith only [hxt,hη]) hcont h0)
      have hft_le := hF_trunc_le (x + W h ω, t + (h : ℝ))
      linarith [abs_sub (f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)))
        (F_trunc (x + W h ω, t + (h : ℝ)))]
  have hA_set_meas : NullMeasurableSet A_setᶜ P :=
    hpast_meas.nullMeasurable hA_path_meas.compl
  calc |∫ ω, ((f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) -
          (if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0)) -
          (F_trunc (x + W h ω, t + (h : ℝ)) -
          (if past ω ∈ A_path then F_trunc (x + W h ω, t + (h : ℝ)) else 0))) ∂P|
      ≤ ∫ ω, ‖(f (x + W (exitDelay W 0 0 η x t ω) ω, t + (exitDelay W 0 0 η x t ω : ℝ)) -
          (if past ω ∈ A_path then Φ_exit ((x + W h ω, t + (h : ℝ)), fut ω) else 0)) -
          (F_trunc (x + W h ω, t + (h : ℝ)) -
          (if past ω ∈ A_path then F_trunc (x + W h ω, t + (h : ℝ)) else 0))‖ ∂P :=
        abs_integral_le_integral_norm _
    _ ≤ ∫ ω, A_setᶜ.indicator (fun _ => 2 * M) ω ∂P :=
        integral_mono_ae ((hf_int.sub hA_int1).sub (hFt_int.sub hA_int2)).norm
          (integrable_const (2 * M) |>.indicator₀ hA_set_meas) hdom
    _ = 2 * M * P.real A_setᶜ := by
        rw [integral_indicator₀ hA_set_meas, setIntegral_const, smul_eq_mul, mul_comm]
    _ = 2 * M * P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ η / 8 < ‖W s ω‖} := by
        exact congrArg (fun r => 2 * M * r) (measureReal_congr hbad_ae)

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev T (n : ℕ) := V n × ℝ

noncomputable def ratio {n : ℕ} (a v : T n) :=
  (1 - a.2*v.2) ^ (-(n : ℝ)/2) *
    Real.exp ((2*a.2*⟪a.1,v.1⟫ - a.2^3*‖v.1‖^2 - v.2*‖a.1‖^2) / (2*(1 - a.2*v.2)))

lemma ratio_zero {n} (a : T n) : ratio a 0 = 1 := by simp [ratio]

lemma ratio_pos {n} {a v : T n} (ha : |a.2| ≤ 1) (hv : ‖v‖ ≤ 1/2) : 0 < 1 - a.2*v.2 := by
  have h : |v.2| ≤ 1/2 := (norm_snd_le v).trans hv
  have e := mul_le_mul ha h (abs_nonneg _) zero_le_one
  rw [← abs_mul] at e
  linarith [le_abs_self (a.2*v.2)]

lemma ratio_eq {n} (z : V n) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (v : T n) (hv : ‖v‖ ≤ 1/2) :
    heatKernel n (z - h^2 • v.1) (h - h^2 * v.2) =
      ratio (z,h) v * heatKernel n z h := by
  have hd : 0 < 1-h*v.2 := ratio_pos (a := (z,h)) (by simpa [abs_of_pos hh]) hv
  have he : h - h^2 * v.2 = h * (1-h*v.2) := by ring
  rw [he, heatKernel_of_pos _ _ (mul_pos hh hd), heatKernel_of_pos _ _ hh]
  unfold ratio
  dsimp only
  rw [← mul_assoc (2*Real.pi) h, Real.mul_rpow (by positivity) hd.le,
    mul_mul_mul_comm ((1-h*v.2)^(-(n:ℝ)/2)) _ _ _, ← Real.exp_add,
    mul_comm ((1-h*v.2)^(-(n:ℝ)/2)), norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  congr 2
  field_simp
  ring

lemma ratio_smooth {n} {a v : T n} (ha : |a.2| ≤ 1) (hv : ‖v‖ ≤ 1/2) :
    ContDiffAt ℝ 2 (Function.uncurry (ratio (n := n))) (a,v) := by
  have hd := ratio_pos ha hv
  unfold Function.uncurry ratio
  apply ContDiffAt.mul
  · apply ContDiffAt.rpow_const_of_ne
    · fun_prop
    · exact hd.ne'
  · apply ContDiffAt.exp
    apply ContDiffAt.div
    · exact (((contDiffAt_const.mul contDiffAt_fst.snd).mul
        (contDiffAt_fst.fst.inner ℝ contDiffAt_snd.fst)).sub
        ((contDiffAt_fst.snd.pow 3).mul (contDiffAt_snd.fst.norm_sq ℝ))).sub
        (contDiffAt_snd.snd.mul (contDiffAt_fst.fst.norm_sq ℝ))
    · fun_prop
    · exact (mul_pos (by norm_num : (0:ℝ)<2) hd).ne'

noncomputable def derR {n} (a : T n) := fderiv ℝ (ratio a)

lemma ratio_deriv {n} {a v : T n} (ha : |a.2| ≤ 1) (hv : ‖v‖ ≤ 1/2) :
    ContDiffAt ℝ 1 (Function.uncurry (derR (n := n))) (a,v) := by
  refine ContDiffAt.fderiv (n := 2) (f := fun p : T n × T n => ratio p.1) (g := Prod.snd)
    ?_ contDiffAt_snd (by norm_num)
  exact (ratio_smooth ha hv).comp ((a,v),v)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma ratio_bound (n : ℕ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : T n, ‖a.1‖ ≤ R → |a.2| ≤ 1 →
      ∀ v : T n, ‖v‖ ≤ 1/2 → |ratio a v - 1 - derR a 0 v| ≤ B * ‖v‖^2 := by
  let S := (Metric.closedBall (0 : V n) R ×ˢ Icc (-1:ℝ) 1) ×ˢ Metric.closedBall (0 : T n) (1/2)
  have hs : IsCompact S := ((isCompact_closedBall _ _).prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun p : T n × T n => fderiv ℝ (derR p.1) p.2) S := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    suffices hd : ContDiffAt ℝ 0 (fun q : T n × T n => fderiv ℝ (derR q.1) q.2) p from hd.continuousAt
    refine ContDiffAt.fderiv (f := fun q : T n × T n => derR q.1) (g := Prod.snd)
      (n := 1) ?_ contDiffAt_snd (by norm_num)
    have hv := mem_closedBall_zero_iff.mp hp.2
    exact (ratio_deriv (a := p.1) (abs_le.mpr hp.1.2) hv).comp (p,p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (f := fun p : T n × T n => fderiv ℝ (derR p.1) p.2) hc
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B,hB,fun a hz ht v hv => ?_⟩
  have hzero : (0 : T n) ∈ Metric.closedBall 0 ‖v‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hmem : v ∈ Metric.closedBall 0 ‖v‖ := mem_closedBall_zero_iff.mpr le_rfl
  have cv := convex_closedBall (0 : T n) ‖v‖
  have hdf : ∀ w ∈ Metric.closedBall (0:T n) ‖v‖, DifferentiableAt ℝ (ratio a) w := by
    intro w hw
    have hh := ratio_smooth ht ((mem_closedBall_zero_iff.mp hw).trans hv)
    exact (hh.differentiableAt (by norm_num)).comp w (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hdg : ∀ w ∈ Metric.closedBall (0:T n) ‖v‖, DifferentiableAt ℝ (derR a) w := by
    intro w hw
    have hh := ratio_deriv ht ((mem_closedBall_zero_iff.mp hw).trans hv)
    exact (hh.differentiableAt (by norm_num)).comp w (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hb : ∀ w ∈ Metric.closedBall (0:T n) ‖v‖, ‖fderiv ℝ (derR a) w‖ ≤ B := by
    intro w hw
    exact (hC (a,w) ⟨⟨mem_closedBall_zero_iff.mpr hz,abs_le.mp ht⟩,
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans hv)⟩).trans (le_max_left _ _)
  have he : ∀ w ∈ Metric.closedBall (0:T n) ‖v‖, ‖fderiv ℝ (ratio a) w - derR a 0‖ ≤ B*‖v‖ := by
    intro w hw
    have h := cv.norm_image_sub_le_of_norm_fderiv_le hdg hb hzero hw
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hB)
  have hh := cv.norm_image_sub_le_of_norm_fderiv_le' hdf he hzero hmem
  simpa only [ratio_zero, sub_zero, Real.norm_eq_abs, mul_assoc, sq] using hh

lemma int_supported {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {R M : ℝ}
    {g : V n → ℝ} (mg : Measurable g) (bg : ∀ z, |g z| ≤ M)
    (sg : ∀ z, R < ‖z‖ → g z = 0) {d : V n → E} (hd : Continuous d) :
    Integrable (fun z => g z • d z) μ := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : V n) R).exists_bound_of_continuousOn (f := d) hd.continuousOn
  have hm : 0 ≤ M := (abs_nonneg _).trans (bg 0)
  refine Integrable.of_bound (mg.aestronglyMeasurable.smul hd.aestronglyMeasurable) (M * max K 0) ?_
  refine ae_of_all _ fun z => ?_
  by_cases hz : R < ‖z‖
  · rw [sg z hz,zero_smul,norm_zero]; positivity
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (bg z) ((hK z (mem_closedBall_zero_iff.mpr (le_of_not_gt hz))).trans
    (le_max_left _ _)) (norm_nonneg _) hm

lemma avg_ratio {n : ℕ} {R B M h : ℝ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    {g : V n → ℝ} (mg : Measurable g) (bg : ∀ z, |g z| ≤ M)
    (sg : ∀ z, R < ‖z‖ → g z = 0) (hh : 0 < h) (hu : h ≤ 1)
    (hb : 0 ≤ B) (hB : ∀ a : T n, ‖a.1‖ ≤ R → |a.2| ≤ 1 →
      ∀ v : T n, ‖v‖ ≤ 1/2 → |ratio a v - 1 - derR a 0 v| ≤ B * ‖v‖^2) :
    ∃ L : T n →L[ℝ] ℝ, ∀ v : T n, ‖v‖ ≤ 1/2 →
      |(∫ z, g z * ratio (z,h) v ∂μ) - (∫ z, g z ∂μ) - L v| ≤ M*B*‖v‖^2 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (bg 0)
  have ha (z : V n) : |(z,h).2| ≤ 1 := by simpa [abs_of_pos hh]
  let D := fun z : V n => derR (z,h) 0
  have hd : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (ratio_deriv (a := (z,h)) (v := 0) (ha z) (by simp)).continuousAt.comp
      (f := fun y : V n => ((y,h),(0 : T n))) (by fun_prop)
  have hi := int_supported μ mg bg sg hd
  refine ⟨∫ z, g z • D z ∂μ, fun v hv => ?_⟩
  have hr : Continuous (fun z : V n => ratio (z,h) v) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (ratio_smooth (a := (z,h)) (ha z) hv).continuousAt.comp
      (f := fun y : V n => ((y,h),v)) (by fun_prop)
  have hi1 : Integrable (fun z => g z * ratio (z,h) v) μ := int_supported μ mg bg sg hr
  have hi2 : Integrable g μ := Integrable.of_bound mg.aestronglyMeasurable M
    (ae_of_all _ fun z => by simpa using bg z)
  have hi3 : Integrable (fun z => (g z • D z) v) μ :=
    int_supported μ mg bg sg (hd.clm_apply continuous_const)
  rw [ContinuousLinearMap.integral_apply hi v, ← integral_sub hi1 hi2]
  have he := integral_sub (hi1.sub hi2) hi3
  simp only [Pi.sub_apply] at he
  rw [← he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint := ((hi1.sub hi2).sub hi3).norm
  simp only [Pi.sub_apply] at hint
  refine (integral_mono hint (integrable_const (M*B*‖v‖^2)) (fun z => ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs,ContinuousLinearMap.smul_apply,smul_eq_mul]
  by_cases hz : R < ‖z‖
  · rw [sg z hz]; simp only [zero_mul,sub_self,abs_zero]; positivity
  rw [show g z * ratio (z,h) v - g z - g z * D z v = g z * (ratio (z,h) v - 1 - D z v) by ring,
    abs_mul, mul_assoc M]
  exact mul_le_mul (bg z) (hB (z,h) (not_lt.mp hz) (ha z) v hv) (abs_nonneg _) hm

lemma from_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hd : 0 < δ)
    (ha : ∀ h : ℝ, 0 < h → h ≤ δ → ∃ L : E →L[ℝ] ℝ, ∀ p : E, ‖p‖ ≤ h ^ 5 →
      |f p - f 0 - L p| ≤ C * h ^ 6) : DifferentiableAt ℝ f 0 := by
  let r (k : ℕ) := δ * (1 / 2 : ℝ) ^ k
  have hr k : 0 < r k := by unfold r; positivity
  have hr' k : r k ≤ δ := mul_le_of_le_one_right hd.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hs k : r (k+1) = r k / 2 := by unfold r; rw [pow_succ]; ring
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul δ
  choose L hL using fun k => ha (r k) (hr k) (hr' k)
  have step (k : ℕ) : dist (L k) (L (k+1)) ≤ 64 * C * δ * (1/2 : ℝ)^k := by
    rw [dist_eq_norm, mul_assoc (64*C) δ]
    change _ ≤ 64 * C * r k
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by have := hr k; positivity) ?_
    intro v hv
    let p := r (k+1)^5 • v
    have hp : ‖p‖ = r (k+1)^5 := by simp [p, norm_smul, hv, abs_of_pos (hr _)]
    have hle : r (k+1) ≤ r k := by rw [hs]; linarith [hr k]
    have a := hL k p (hp.le.trans (pow_le_pow_left₀ (hr _).le hle 5))
    have b := (hL (k+1) p hp.le).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr _).le hle 6) hC)
    have d : ‖(L k - L (k+1)) p‖ ≤ 2 * C * r k ^ 6 := by
      rw [ContinuousLinearMap.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]
    dsimp only [p] at d
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (hr _) _)] at d
    apply le_of_mul_le_mul_left _ (pow_pos (hr (k+1)) 5)
    exact d.trans_eq (by rw [hs]; ring)
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) step)
  refine ⟨A, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε hε
  obtain ⟨N,hN⟩ := (eventually_atTop.1 ((hA.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
    (((ht.const_mul (32*C))).eventually (gt_mem_nhds (show 32*C*0 < ε/2 by linarith)))))
  filter_upwards [Metric.ball_mem_nhds (0 : E) (pow_pos (hr N) 5)] with p hp
  rw [zero_add]
  by_cases h : p = 0
  · simp [h]
  have hpn := norm_pos_iff.mpr h
  rw [Metric.mem_ball, dist_zero_right] at hp
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos hpn (pow_pos (hr N) 5))
    ((div_le_one (pow_pos (hr N) 5)).mpr hp.le) (by norm_num : (0:ℝ) < (1/2)^5) (by norm_num)
  let k := N + j
  have he (i : ℕ) : ((1/2:ℝ)^5)^i * r N ^ 5 = r (N+i)^5 := by
    unfold r; rw [pow_add, ← pow_mul, mul_comm 5 i, pow_mul]; ring
  rw [lt_div_iff₀ (pow_pos (hr N) 5), he, ← Nat.add_assoc] at hj
  rw [div_le_iff₀ (pow_pos (hr N) 5), he] at hj'
  have hl : (r k / 2)^5 < ‖p‖ := by rw [← hs]; exact hj
  have hkn := hN k (Nat.le_add_right _ _)
  have hnorm : ‖L k - A‖ < ε / 2 := by rw [← dist_eq_norm]; exact hkn.1
  have hsmall : 32*C*r k < ε/2 := hkn.2
  have hrem : C * r k^6 ≤ ε/2 * ‖p‖ := by
    calc C * r k^6 = 32*C*r k * (r k / 2)^5 := by ring
      _ ≤ ε/2 * ‖p‖ := mul_le_mul hsmall.le hl.le (by have := hr k; positivity) (by positivity)
  calc ‖f p - f 0 - A p‖ = ‖(f p - f 0 - L k p) + (L k - A) p‖ := by
          rw [ContinuousLinearMap.sub_apply]; congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε/2 * ‖p‖ + ε/2 * ‖p‖ :=
      add_le_add (by rw [Real.norm_eq_abs]; exact (hL k p hj').trans hrem)
        (((L k - A).le_opNorm p).trans (mul_le_mul_of_nonneg_right hnorm.le hpn.le))
    _ = ε * ‖p‖ := by ring
set_option maxHeartbeats 600000 in
lemma smooth_heat {n : ℕ} {η M A : ℝ} (hη : 0 < η) (hm : 0 ≤ M) (ha : 0 ≤ A)
    {G g : T n → ℝ} (mg : Measurable g) (bg : ∀ p, |g p| ≤ M)
    (sg : ∀ p, η < ‖p.1‖ → g p = 0)
    (law : ∀ h : ℝ, 0 < h → ∃ μ : Measure (V n), IsProbabilityMeasure μ ∧
      ∀ u : V n → ℝ, Measurable u → (∫ z, u z ∂μ) = ∫ z, u z * heatKernel n z h)
    (approx : ∀ p : T n, Real.sqrt (‖p.1‖^2 + p.2^2) ≤ η/2 → ∀ s : ℝ, 0 < s → s ≤ η/8 →
      |G p - ∫ z : V n, g (p.1+z,p.2+s) * heatKernel n z s| ≤ A*s^6) :
    DifferentiableAt ℝ G 0 := by
  obtain ⟨B,hb,hB⟩ := ratio_bound n η
  refine from_approx (C := 128*A + M*B) (δ := min (1/2) (η/16)) (by positivity) (by positivity) ?_
  intro h hh hh'
  obtain ⟨hu,he⟩ := le_min_iff.mp hh'
  have hone : h ≤ 1 := by linarith
  have h3 : h^3 ≤ 1/2 := (pow_le_of_le_one hh.le hone (by decide : 3 ≠ 0)).trans hu
  have h5 : h^5 ≤ h/2 := by
    calc h^5 = h * h^4 := by ring
      _ ≤ h * (1/2) := mul_le_mul_of_nonneg_left
        ((pow_le_of_le_one hh.le hone (by decide : 4 ≠ 0)).trans hu) hh.le
      _ = _ := by ring
  obtain ⟨μ,hμ,hlaw⟩ := law h hh
  letI : IsProbabilityMeasure μ := hμ
  let u := fun z : V n => g (z,h)
  have mu : Measurable u := mg.comp (measurable_id.prodMk measurable_const)
  obtain ⟨L,hL⟩ := avg_ratio μ mu (fun z => bg (z,h)) (fun z => sg (z,h)) hh hone hb hB
  refine ⟨(h^2)⁻¹ • L, fun p hp => ?_⟩
  let v : T n := (h^2)⁻¹ • p
  have hv : ‖v‖ ≤ h^3 := by
    rw [show v = (h^2)⁻¹ • p from rfl,norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    exact hp.trans_eq (by ring)
  have hsmall := hv.trans h3
  have hpv : h^2 • v = p := smul_inv_smul₀ (by positivity) _
  have hx : ‖p.1‖ ≤ h/2 := (norm_fst_le p).trans (hp.trans h5)
  have ht : |p.2| ≤ h/2 := (norm_snd_le p).trans (hp.trans h5)
  have hr : Real.sqrt (‖p.1‖^2 + p.2^2) ≤ η/2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hz := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hy := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hy
    linarith only [hz,hy,pow_le_pow_left₀ hh.le he 2,sq_nonneg η]
  have hs : 0 < h - p.2 := by linarith [(abs_le.mp ht).2]
  have hsu : h - p.2 ≤ 2*h := by linarith [(abs_le.mp ht).1]
  have h0 := approx 0 (by simpa using (half_pos hη).le) h hh (by linarith)
  have hf0 : |G 0 - ∫ z, u z ∂μ| ≤ A*h^6 := by
    rw [hlaw u mu]
    simpa [u] using h0
  have hd := approx p hr (h-p.2) hs (by linarith)
  have hratio : Measurable (fun z : V n => ratio (z,h) v) := by
    apply Continuous.measurable
    rw [continuous_iff_continuousAt]
    intro z
    exact (ratio_smooth (a := (z,h)) (by simpa [abs_of_pos hh]) hsmall).continuousAt.comp
      (f := fun y : V n => ((y,h),v)) (by fun_prop)
  have hid : (∫ z, u z * ratio (z,h) v ∂μ) =
      ∫ z : V n, g (p.1 + z,p.2 + (h-p.2)) * heatKernel n z (h-p.2) := by
    rw [hlaw (fun z => u z * ratio (z,h) v) (mu.mul hratio)]
    let b := fun z : V n => u z * heatKernel n (z-p.1) (h-p.2)
    have hid1 : ∀ z, u z * ratio (z,h) v * heatKernel n z h = b z := by
      intro z
      have hy := ratio_eq z hh hone v hsmall
      have h1 : h^2 • v.1 = p.1 := congrArg Prod.fst hpv
      have h2 : h^2 * v.2 = p.2 := congrArg Prod.snd hpv
      rw [h1,h2] at hy
      rw [mul_assoc, ← hy]
    simp_rw [hid1]
    rw [← integral_add_left_eq_self b p.1]
    simp [b,u]
  rw [← hid] at hd
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsu 6) ha)
  have hlin := (hL v hsmall).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (mul_nonneg hm hb))
  have hLv : ((h^2)⁻¹ • L) p = L v := by simp [v]
  rw [hLv, abs_le]
  constructor <;> linarith only [(abs_le.mp hd').1, (abs_le.mp hd').2,
    (abs_le.mp hf0).1,(abs_le.mp hf0).2,(abs_le.mp hlin).1,(abs_le.mp hlin).2,
    mul_nonneg ha (show (0:ℝ) ≤ h^6 by positivity)]

lemma measurable_integral_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (fun x => ∫ y, f (x, y) ∂ν) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1600000 in
lemma main_origin_pos {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContinuousOn f {p : EuclideanSpace ℝ (Fin n) × ℝ |
      Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η})
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P) :
    DifferentiableAt ℝ (F P W 0 0 η f) (0, 0) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_on_sphere hη hf
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) = η}
  let fS : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := S.indicator f
  have hfS_meas : Measurable fS := measurable_indicator_sphere η hf
  have hfS_le : ∀ p, |fS p| ≤ M := fun p => by
    by_cases hp : p ∈ S
    · simp only [fS, Set.indicator_of_mem hp]; exact hM p hp
    · simp [fS, Set.indicator_of_notMem hp, hM_nn]
  let μ_rat : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin n)) :=
    P.map (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω)
  have hW_rat_meas : AEMeasurable (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω) P :=
    aemeasurable_pi_iff.mpr fun q => IsStdBrownian.aemeasurable_eval hW q
  haveI : IsProbabilityMeasure μ_rat := Measure.isProbabilityMeasure_map hW_rat_meas
  let F_trunc : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p =>
    if Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) < 3 * η / 4 then
      ∫ γ, fS (qExitPoint η p γ) ∂μ_rat
    else 0
  have hF_trunc_eq : ∀ p, Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) < 3 * η / 4 →
      F_trunc p = F P W 0 0 η f p := by
    intro p hp
    dsimp [F_trunc]
    rw [if_pos hp]
    unfold F
    have hae : ∀ᵐ ω ∂P,
        f (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω, p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) =
        fS (qExitPoint η p (fun q => W (q : ℝ≥0) ω)) := by
      filter_upwards [IsStdBrownian.ae_continuous hW, IsStdBrownian.ae_eval_zero hW] with ω hcont h0
      have hmem : (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω,
          p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) ∈ S :=
        exitPoint_mem_sphere W hη (p := p) (by linarith) hcont h0
      dsimp [fS]
      rw [qExitPoint_eq_exitPoint W hη p ω hcont, Set.indicator_of_mem hmem]
    rw [integral_congr_ae hae]
    exact integral_map hW_rat_meas
      (hfS_meas.comp ((measurable_qExitPoint η).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hF_trunc_zero : ∀ p, ¬ Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) < 3 * η / 4 → F_trunc p = 0 := by
    intro p hp; dsimp [F_trunc]; rw [if_neg hp]
  have hF_trunc_le : ∀ p, |F_trunc p| ≤ M := by
    intro p
    dsimp [F_trunc]
    split_ifs
    · calc |∫ γ, fS (qExitPoint η p γ) ∂μ_rat|
          ≤ ∫ γ, ‖fS (qExitPoint η p γ)‖ ∂μ_rat := abs_integral_le_integral_norm _
        _ ≤ ∫ _γ, M ∂μ_rat := by
            refine integral_mono ?_ (integrable_const M) fun γ => by
              simpa [Real.norm_eq_abs] using hfS_le _
            exact (Integrable.of_bound
              (hfS_meas.comp ((measurable_qExitPoint η).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
              M (ae_of_all _ fun γ => by simpa [Real.norm_eq_abs] using hfS_le _)).norm
        _ = M := by simp
    · rw [abs_zero]; exact hM_nn
  have hF_trunc_meas : Measurable F_trunc := by
    dsimp [F_trunc]
    refine Measurable.ite
      (measurableSet_lt ((((measurable_fst.norm.pow_const 2).add (measurable_snd.pow_const 2)).sqrt)) measurable_const)
      (measurable_integral_prod_right (hfS_meas.comp (measurable_qExitPoint η)))
      measurable_const
  let J := ∫ x : ℝ, x^12 ∂(gaussianReal 0 1)
  have hJ : 0 ≤ J := integral_nonneg fun x => by positivity
  let A := 2 * M * ((n:ℝ)^7 * J / (η/8)^12)
  refine smooth_heat (G := F P W 0 0 η f) (g := F_trunc) (A := A)
    hη hM_nn (by unfold A; positivity) hF_trunc_meas hF_trunc_le ?_ ?_ ?_
  · intro p hp
    apply hF_trunc_zero
    have hh := Real.le_sqrt_of_sq_le (show ‖p.1‖^2 ≤ ‖p.1‖^2 + p.2^2 from
      le_add_of_nonneg_right (sq_nonneg _))
    linarith only [hh,hp,hη]
  · intro h hh
    let s : ℝ≥0 := ⟨h, hh.le⟩
    refine ⟨P.map (W s), Measure.isProbabilityMeasure_map (IsStdBrownian.aemeasurable_eval hW s),
      fun u hu => ?_⟩
    rw [integral_map (IsStdBrownian.aemeasurable_eval hW s) hu.aestronglyMeasurable]
    exact IsStdBrownian.integral_eval (t := s) hW hh hu.aestronglyMeasurable
  · intro p hp s hs hs'
    let r : ℝ≥0 := ⟨s, hs.le⟩
    have hw := weak_markov_F_trunc hn hW hη hf hM_nn hM F_trunc hF_trunc_eq hF_trunc_le
      hF_trunc_meas (x := p.1) (t := p.2) hp (h := r) hs hs'
    have hm : Measurable (fun z : V n => F_trunc (p.1 + z,p.2 + s)) :=
      hF_trunc_meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    have heq := IsStdBrownian.integral_eval (t := r) hW hs hm.aestronglyMeasurable
    change (∫ ω, F_trunc (p.1 + W r ω,p.2 + s) ∂P) =
      ∫ z : V n, F_trunc (p.1 + z,p.2 + s) * heatKernel n z s at heq
    rw [← heq]
    refine hw.trans ((mul_le_mul_of_nonneg_left
      (prob_sup_norm_gt_le hn hW (h := r) hs (c := η/8) (by positivity)) (by positivity)).trans_eq ?_)
    change 2 * M * ((n:ℝ)^7 * s^6 * J / (η/8)^12) = A * s^6
    unfold A
    ring

end OMA.P_mo_111088

theorem OMA.solution : type_of% @OMA.S_mo_111088.main := by
  intro n xbar tbar η hη f hf Ω _ P _ W hW
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact OMA.P_mo_111088.main_zero xbar tbar η hη f Ω P W
  · have htrans : F P W xbar tbar η f =
        (fun p => F P W 0 0 η (fun q => f (xbar + q.1, tbar + q.2)) (p.1 - xbar, p.2 - tbar)) := by
      ext ⟨x, t⟩
      have h1 := OMA.P_mo_111088.F_translate P W xbar tbar η f (x - xbar, t - tbar)
      simpa only [show xbar + (x - xbar) = x by abel, show tbar + (t - tbar) = t by ring] using h1
    rw [htrans]
    have hf' : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ => f (xbar + q.1, tbar + q.2))
        {q : EuclideanSpace ℝ (Fin n) × ℝ | Real.sqrt (‖q.1‖ ^ 2 + q.2 ^ 2) = η} := by
      refine hf.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)).continuousOn ?_
      intro q hq
      simpa using hq
    have hd0 := OMA.P_mo_111088.main_origin_pos hn hη hf' P hW
    have hshift : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1 - xbar, p.2 - tbar)) (xbar, tbar) :=
      (differentiableAt_fst.sub (differentiableAt_const _)).prodMk
        (differentiableAt_snd.sub (differentiableAt_const _))
    let sh := fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1 - xbar, p.2 - tbar)
    have hd : DifferentiableAt ℝ (F P W 0 0 η (fun q => f (xbar + q.1, tbar + q.2))) (sh (xbar,tbar)) := by
      simpa [sh] using hd0
    exact hd.comp (xbar,tbar) hshift

