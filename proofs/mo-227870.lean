import OMAStatements.S_mo_227870

namespace OMA.P_mo_227870

open OMA.S_mo_227870
open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff Topology BigOperators

private theorem finiteNets_tendsto {α : Type} (F : ℕ → α → ℝ) (L : α → ℝ)
    (s : ℕ → ℕ)
    (hnet : ∀ δ > (0 : ℝ), ∃ J : Finset ℕ, ∀ k, ∃ j ∈ J,
      ∀ a, |F k a - F j a| ≤ δ)
    (hpoint : ∀ a, Tendsto (fun r => F (s r) a) atTop (𝓝 (L a))) :
    ∀ ε > (0 : ℝ), ∀ᶠ r in atTop, ∀ a, |F (s r) a - L a| ≤ ε := by
  classical
  intro ε hε
  obtain ⟨J, hJ⟩ := hnet (ε / 2) (by positivity)
  have he : ∀ j ∈ J, ∀ᶠ r in atTop,
      (∀ a, |F (s r) a - F j a| ≤ ε / 2) → ∀ a, |F j a - L a| ≤ ε / 2 := by
    intro j _
    by_cases h : ∀ a, |F j a - L a| ≤ ε / 2
    · exact Eventually.of_forall fun _ _ => h
    · push Not at h
      obtain ⟨a, ha⟩ := h
      have ht : Tendsto (fun r => |F j a - F (s r) a|) atTop (𝓝 |F j a - L a|) :=
        (tendsto_const_nhds.sub (hpoint a)).abs
      filter_upwards [ht.eventually (lt_mem_nhds ha)] with r hr hc
      exact False.elim (hr.not_ge (by simpa only [abs_sub_comm] using hc a))
  filter_upwards [(Filter.eventually_all_finset J).2 he] with r hr a
  obtain ⟨j, hj, hd⟩ := hJ (s r)
  have hl := hr j hj hd a
  calc
    |F (s r) a - L a| ≤ |F (s r) a - F j a| + |F j a - L a| := abs_sub_le _ _ _
    _ ≤ ε := by linarith [hd a]

section Moments

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem simple_apply_eq (A : X → E →L[ℝ] ℝ) (S : SimpleFunc X E) (x : X) :
    A x (S x) = ∑ c ∈ S.range, (S ⁻¹' {c}).indicator (fun y => A y c) x := by
  classical
  symm
  rw [Finset.sum_eq_single (S x)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · exact fun h => (h (SimpleFunc.mem_range_self S x)).elim

private theorem simple_apply_measurable (A : X → E →L[ℝ] ℝ)
    (hA : ∀ c, AEMeasurable (fun x => A x c) μ) (S : SimpleFunc X E) :
    AEStronglyMeasurable (fun x => A x (S x)) μ := by
  simp_rw [simple_apply_eq A S]
  exact S.range.aestronglyMeasurable_fun_sum fun c _ =>
    ((hA c).indicator (S.measurableSet_fiber c)).aestronglyMeasurable

private theorem apply_aestronglyMeasurable (A : X → E →L[ℝ] ℝ)
    (hA : ∀ c, AEMeasurable (fun x => A x c) μ) {F : X → E}
    (hF : AEStronglyMeasurable F μ) : AEStronglyMeasurable (fun x => A x (F x)) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => simple_apply_measurable A hA (hF.stronglyMeasurable_mk.approx k)) ?_
  filter_upwards [hF.ae_eq_mk] with x hx
  rw [hx]
  exact ((A x).continuous.tendsto _).comp (hF.stronglyMeasurable_mk.tendsto_approx x)

private theorem apply_integrable (A : X → E →L[ℝ] ℝ)
    (hA : ∀ c, AEMeasurable (fun x => A x c) μ)
    (hAn : ∀ x c, ‖A x c‖ ≤ ‖c‖) {F : X → E}
    (hF : Integrable F μ) : Integrable (fun x => A x (F x)) μ :=
  hF.norm.mono' (apply_aestronglyMeasurable A hA hF.aestronglyMeasurable)
    (Eventually.of_forall fun x => hAn x (F x))

private theorem integral_apply_dist_le (A : X → E →L[ℝ] ℝ)
    (hA : ∀ c, AEMeasurable (fun x => A x c) μ)
    (hAn : ∀ x c, ‖A x c‖ ≤ ‖c‖) {F G : X → E}
    (hF : Integrable F μ) (hG : Integrable G μ) :
    dist (∫ x, A x (F x) ∂μ) (∫ x, A x (G x) ∂μ) ≤ ∫ x, ‖F x - G x‖ ∂μ := by
  rw [dist_eq_norm, ← integral_sub (apply_integrable A hA hAn hF) (apply_integrable A hA hAn hG)]
  simp_rw [← map_sub]
  exact norm_integral_le_of_norm_le ((hF.sub hG).norm) (Eventually.of_forall fun x =>
    hAn x (F x - G x))

private theorem integral_apply_tendsto [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [IsFiniteMeasure μ]
    (A : ℕ → X → E →L[ℝ] ℝ) (B : X → E →L[ℝ] ℝ)
    (hA : ∀ r c, AEMeasurable (fun x => A r x c) μ)
    (hB : ∀ c, AEMeasurable (fun x => B x c) μ)
    (hAn : ∀ r x c, ‖A r x c‖ ≤ ‖c‖) (hBn : ∀ x c, ‖B x c‖ ≤ ‖c‖)
    (hweak : ∀ (c : E) (g : X → ℝ), Integrable g μ →
      Tendsto (fun r => ∫ x, A r x c * g x ∂μ) atTop (𝓝 (∫ x, B x c * g x ∂μ)))
    {F : X → E} (hF : Integrable F μ) :
    Tendsto (fun r => ∫ x, A r x (F x) ∂μ) atTop (𝓝 (∫ x, B x (F x) ∂μ)) := by
  classical
  have hsimple (S : SimpleFunc X E) :
      Tendsto (fun r => ∫ x, A r x (S x) ∂μ) atTop (𝓝 (∫ x, B x (S x) ∂μ)) := by
    have expand (D : X → E →L[ℝ] ℝ) (hD : ∀ c, AEMeasurable (fun x => D x c) μ)
        (hDn : ∀ x c, ‖D x c‖ ≤ ‖c‖) :
        (∫ x, D x (S x) ∂μ) =
          ∑ c ∈ S.range, ∫ x, D x c * (S ⁻¹' {c}).indicator (fun _ => (1 : ℝ)) x ∂μ := by
      simp_rw [simple_apply_eq D S]
      rw [integral_finsetSum]
      · congr 1
        ext c
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ S ⁻¹' {c} <;> simp [hx]
      · intro c _
        have hi : Integrable (fun x => D x c) μ :=
          (integrable_const ‖c‖).mono' (hD c).aestronglyMeasurable
            (Eventually.of_forall fun x => hDn x c)
        exact hi.indicator (S.measurableSet_fiber c)
    simp_rw [expand _ (hA _) (hAn _), expand _ hB hBn]
    exact tendsto_finsetSum _ fun c _ =>
      hweak c _ ((integrable_const 1).indicator (S.measurableSet_fiber c))
  let F' := hF.aestronglyMeasurable.mk F
  have heq : F =ᵐ[μ] F' := hF.aestronglyMeasurable.ae_eq_mk
  have hF' : Integrable F' μ := hF.congr heq
  have hm : Measurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let S (j : ℕ) : SimpleFunc X E := SimpleFunc.approxOn F' hm (range F' ∪ {0}) 0 (by simp) j
  have happ : Tendsto (fun j => ∫ x, ‖S j x - F' x‖ ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_approxOn_sub hm hF'
  have houter (D : X → E →L[ℝ] ℝ) :
      (∫ x, D x (F x) ∂μ) = ∫ x, D x (F' x) ∂μ :=
    integral_congr_ae (heq.mono fun x hx => congrArg (D x) hx)
  simp_rw [houter]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (happ.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  change (∫ x, ‖S j x - F' x‖ ∂μ) < ε / 3 at hj
  have hSj : Integrable (S j) μ := (S j).integrable_of_isFiniteMeasure
  filter_upwards [Metric.tendsto_nhds.1 (hsimple (S j)) (ε / 3) (by positivity)] with r hr
  calc
    dist (∫ x, A r x (F' x) ∂μ) (∫ x, B x (F' x) ∂μ)
      ≤ dist (∫ x, A r x (F' x) ∂μ) (∫ x, A r x (S j x) ∂μ) +
        dist (∫ x, A r x (S j x) ∂μ) (∫ x, B x (S j x) ∂μ) +
        dist (∫ x, B x (S j x) ∂μ) (∫ x, B x (F' x) ∂μ) :=
          dist_triangle4 _ _ _ _
    _ < ε := by
      have h₁ := integral_apply_dist_le (A r) (hA r) (hAn r) hSj hF'
      rw [dist_comm] at h₁
      have h₂ := integral_apply_dist_le B hB hBn hSj hF'
      linarith

end Moments

section Flux

variable {M : ℝ}

private noncomputable def extend (hM : 0 < M) (f : C(Icc (-M) M, ℝ)) : C(ℝ, ℝ) :=
  let h : -M ≤ M := by linarith
  ⟨fun l => f (projIcc (-M) M h l), f.continuous.comp (continuous_projIcc (h := h))⟩

private theorem norm_extend_le (hM : 0 < M) (f : C(Icc (-M) M, ℝ)) (l : ℝ) :
    ‖extend hM f l‖ ≤ ‖f‖ := by
  simpa only [extend, ContinuousMap.coe_mk] using
    ContinuousMap.norm_coe_le_norm f (projIcc (-M) M (by linarith) l)

private theorem extend_integrable (hM : 0 < M) (ρ : ProbabilityMeasure ℝ)
    (f : C(Icc (-M) M, ℝ)) : Integrable (extend hM f) (ρ : Measure ℝ) :=
  (integrable_const ‖f‖).mono' (extend hM f).continuous.aestronglyMeasurable
    (Eventually.of_forall (norm_extend_le hM f))

private theorem norm_integral_extend_le (hM : 0 < M) (ρ : ProbabilityMeasure ℝ)
    (f : C(Icc (-M) M, ℝ)) : ‖∫ l, extend hM f l ∂(ρ : Measure ℝ)‖ ≤ ‖f‖ := by
  simpa using
    (norm_integral_le_of_norm_le_const
      (μ := (ρ : Measure ℝ)) (f := extend hM f) (C := ‖f‖)
      (Eventually.of_forall (norm_extend_le hM f)))

private noncomputable def moment (hM : 0 < M) (ρ : ProbabilityMeasure ℝ) :
    C(Icc (-M) M, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ l, extend hM f l ∂(ρ : Measure ℝ)
      map_add' := fun f g => by
        have h := integral_add (extend_integrable hM ρ f) (extend_integrable hM ρ g)
        simpa only [extend, ContinuousMap.coe_mk, ContinuousMap.add_apply] using h
      map_smul' := fun c f => by
        have h := integral_smul (μ := (ρ : Measure ℝ)) c (extend hM f : ℝ → ℝ)
        simpa only [extend, ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
          using h }
    1 (fun f => by
      change ‖∫ l, extend hM f l ∂(ρ : Measure ℝ)‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_integral_extend_le hM ρ f)

private theorem norm_moment_le (hM : 0 < M) (ρ : ProbabilityMeasure ℝ)
    (f : C(Icc (-M) M, ℝ)) : ‖moment hM ρ f‖ ≤ ‖f‖ :=
  norm_integral_extend_le hM ρ f

variable {n : ℕ} {Ω K : Set (Space n)} {φ : Space n → ℝ → Space n}

private noncomputable def scalarFlux (p : ℝ) (ψ : Space n → ℝ) (x : Space n) (l : ℝ) : ℝ :=
  -(fderiv ℝ ψ x (φ x (max p l) - φ x p))

private noncomputable def fluxMap (p : ℝ) (ψ : Space n → ℝ) (x : Space n) :
    C(Icc (-M) M, ℝ) :=
  ContinuousMap.mkD (fun l => scalarFlux (φ := φ) p ψ x l) 0

private theorem scalarFlux_continuous (p : ℝ) (ψ : Space n → ℝ) {x : Space n}
    (hx : Continuous (φ x)) : Continuous (scalarFlux (φ := φ) p ψ x) := by
  unfold scalarFlux
  exact ((fderiv ℝ ψ x).continuous.comp
    ((hx.comp (continuous_const.max continuous_id)).sub continuous_const)).neg

private theorem ae_flux_val (p : ℝ) (ψ : Space n → ℝ)
    (hc : ∀ᵐ x ∂volume.restrict K, Continuous (φ x)) :
    ∀ᵐ x ∂volume.restrict K, ∀ l : Icc (-M) M,
      fluxMap (φ := φ) p ψ x l = scalarFlux (φ := φ) p ψ x l := by
  filter_upwards [hc] with x hx l
  exact ContinuousMap.mkD_apply_of_continuous
    ((scalarFlux_continuous p ψ hx).comp continuous_subtype_val)

private theorem fluxMap_int [Nonempty (Icc (-M) M : Set ℝ)]
    (hM : 0 < M) (hK : IsCompact K) (hsub : K ⊆ Ω) (hφ : FluxCondition Ω φ)
    (p : ℝ) (ψ : Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Integrable (fluxMap (M := M) (φ := φ) p ψ) (volume.restrict K) := by
  have hle : (volume : Measure (Space n)).restrict K ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ hsub
  have hc := hφ.2.1.filter_mono (ae_mono hle)
  have he := ae_flux_val (M := M) p ψ hc
  have hd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  borelize C(Icc (-M) M, ℝ)
  let ev (f : C(Icc (-M) M, ℝ)) (j : ℕ) := f (denseSeq (Icc (-M) M : Set ℝ) j)
  have hev : Continuous ev := continuous_pi fun _ => continuous_eval_const _
  have hemb : MeasurableEmbedding ev := hev.measurableEmbedding (by
    intro f g h
    apply ContinuousMap.ext
    exact congr_fun ((denseRange_denseSeq _).equalizer f.continuous g.continuous h))
  have hm : AEMeasurable (fluxMap (M := M) (φ := φ) p ψ) (volume.restrict K) := by
    apply hemb.aemeasurable_comp_iff.1
    apply aemeasurable_pi_iff.2
    intro j
    let l := denseSeq (Icc (-M) M : Set ℝ) j
    have h₁ := (hφ.1 (max p (l : ℝ))).mono_measure hle
    have h₂ := (hφ.1 p).mono_measure hle
    have hval : AEMeasurable (scalarFlux (φ := φ) p ψ · l) (volume.restrict K) := by
      exact (Continuous.aemeasurable2 (c := fun (T : Space n →L[ℝ] ℝ) (v : Space n) => T v)
        (by fun_prop) hd.aemeasurable (h₁.sub h₂)).neg
    exact hval.congr (he.mono fun x hx => (hx l).symm)
  let N := max M |p|
  have hn : 0 < N := hM.trans_le (le_max_left _ _)
  have hp : p ∈ Icc (-N) N := abs_le.mp (le_max_right M |p|)
  obtain ⟨a, ha, hab⟩ := hφ.2.2 N hn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hfin : IsFiniteMeasure ((volume : Measure (Space n)).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_ne_top
  have hbound : Integrable (fun x => (2 * max D 0) * ‖a x‖) (volume.restrict K) :=
    ((ha K hsub hK).integrable (by norm_num)).norm.const_mul _
  refine hbound.mono' hm.aestronglyMeasurable ?_
  filter_upwards [he, hab.filter_mono (ae_mono hle), ae_restrict_mem hK.isClosed.measurableSet]
    with x hx hax hxK
  have hb : 0 ≤ 2 * max D 0 * ‖a x‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hb).2
  intro l
  have hl : (l : ℝ) ∈ Icc (-N) N :=
    ⟨(neg_le_neg (le_max_left M |p|)).trans l.2.1, l.2.2.trans (le_max_left _ _)⟩
  have hpl : max p (l : ℝ) ∈ Icc (-N) N :=
    ⟨hp.1.trans (le_max_left _ _), max_le hp.2 hl.2⟩
  rw [hx l, scalarFlux, norm_neg]
  calc
    ‖fderiv ℝ ψ x (φ x (max p ↑l) - φ x p)‖
      ≤ ‖fderiv ℝ ψ x‖ * ‖φ x (max p ↑l) - φ x p‖ := (fderiv ℝ ψ x).le_opNorm _
    _ ≤ max D 0 * (2 * ‖a x‖) := by
      gcongr
      · exact (hD x hxK).trans (le_max_left _ _)
      · have h₁ := (hax _ hpl).trans (le_abs_self (a x))
        have h₂ := (hax _ hp).trans (le_abs_self (a x))
        rw [Real.norm_eq_abs]
        linarith [norm_sub_le (φ x (max p ↑l)) (φ x p)]
    _ = _ := by ring

private theorem pairing_eq_moment (hM : 0 < M) (hsub : K ⊆ Ω) (hφ : FluxCondition Ω φ)
    {ν : Family n} (hν : Supported K M ν) (p : ℝ) (ψ : Space n → ℝ) :
    pairing K φ p ν ψ = ∫ x in K, moment hM (ν x) (fluxMap (φ := φ) p ψ x) := by
  have hle : (volume : Measure (Space n)).restrict K ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ hsub
  apply integral_congr_ae
  filter_upwards [ae_flux_val (M := M) p ψ (hφ.2.1.filter_mono (ae_mono hle)),
    hν] with x hx hxν
  change (∫ l, scalarFlux (φ := φ) p ψ x l ∂(ν x : Measure ℝ)) =
    ∫ l, extend hM (fluxMap (φ := φ) p ψ x) l ∂(ν x : Measure ℝ)
  apply integral_congr_ae
  have hmem : ∀ᵐ l ∂(ν x : Measure ℝ), l ∈ Icc (-M) M := mem_ae_iff.mpr hxν
  filter_upwards [hmem] with l hl
  simpa only [extend, ContinuousMap.coe_mk, projIcc_of_mem _ hl] using (hx ⟨l, hl⟩).symm

private theorem weakLimit_supported (hK : IsCompact K) (hsub : K ⊆ Ω)
    {ν : ℕ → Family n} {ν₀ : Family n} (hν₀ : WeakMeasurable Ω ν₀)
    (hs : ∀ k, Supported Ω M (ν k)) (hw : WeakConverges Ω ν ν₀) :
    Supported K M ν₀ := by
  let μ : Measure (Space n) := volume.restrict Ω
  let f : C(ℝ, ℝ) := ⟨fun l => min 1 (max 0 (|l| - M)), by fun_prop⟩
  have hf₀ (l : ℝ) : 0 ≤ f l := le_min zero_le_one (le_max_left _ _)
  have hf₁ (l : ℝ) : f l ≤ 1 := min_le_left _ _
  have hfz (l : ℝ) : f l = 0 ↔ l ∈ Icc (-M) M := by
    change min (1 : ℝ) (max 0 (|l| - M)) = 0 ↔ l ∈ Icc (-M) M
    constructor
    · intro h
      by_contra hn
      have hp : M < |l| := lt_of_not_ge fun hh => hn (abs_le.mp hh)
      have := lt_min zero_lt_one ((sub_pos.mpr hp).trans_le (le_max_right 0 (|l| - M)))
      linarith
    · intro h
      rw [max_eq_left (sub_nonpos.mpr (abs_le.mpr h)), min_eq_right zero_le_one]
  have hfint (ρ : ProbabilityMeasure ℝ) : Integrable f (ρ : Measure ℝ) :=
    (integrable_const (1 : ℝ)).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun l => by rw [Real.norm_of_nonneg (hf₀ l)]; exact hf₁ l)
  let m (x : Space n) := ∫ l, f l ∂(ν₀ x : Measure ℝ)
  have hm₀ (x : Space n) : 0 ≤ m x := integral_nonneg hf₀
  have hm₁ (x : Space n) : m x ≤ 1 := by
    simpa [m] using integral_mono (hfint (ν₀ x)) (integrable_const (1 : ℝ)) hf₁
  have hmes := hK.isClosed.measurableSet
  have hKμ : μ K ≠ ⊤ :=
    ne_of_lt ((Measure.restrict_le_self (μ := volume) (s := Ω) K).trans_lt hK.measure_lt_top)
  let g := K.indicator (fun _ : Space n => (1 : ℝ))
  have hg : Integrable g μ := by
    change Integrable (K.indicator (fun _ => (1 : ℝ))) μ
    exact (integrable_indicator_iff hmes).2 (integrableOn_const hKμ)
  have hzero (r : ℕ) : (∫ x, (∫ l, f l ∂(ν r x : Measure ℝ)) * g x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs r] with x hx
    have hl : ∀ᵐ l ∂(ν r x : Measure ℝ), l ∈ Icc (-M) M := mem_ae_iff.mpr hx
    have hz : (∫ l, f l ∂(ν r x : Measure ℝ)) = 0 :=
      integral_eq_zero_of_ae (hl.mono fun l h => (hfz l).2 h)
    simp [hz]
  have ht := hw f g hg
  change Tendsto (fun r => ∫ x, (∫ l, f l ∂(ν r x : Measure ℝ)) * g x ∂μ) atTop
    (𝓝 (∫ x, m x * g x ∂μ)) at ht
  simp_rw [hzero] at ht
  have hzero₀ : (∫ x, m x * g x ∂μ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  have hres : μ.restrict K = volume.restrict K := by
    change ((volume : Measure (Space n)).restrict Ω).restrict K = _
    rw [Measure.restrict_restrict hmes, inter_eq_left.mpr hsub]
  have him : Integrable m (volume.restrict K) := by
    rw [← hres]
    exact (integrableOn_const (C := (1 : ℝ)) hKμ).mono'
      ((hν₀ f).mono_measure Measure.restrict_le_self).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hm₀ x)]; exact hm₁ x)
  have hzK : (∫ x in K, m x) = 0 := by
    rw [← hres, ← integral_indicator hmes, ← hzero₀]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [g, hx]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hm₀ him).1 hzK] with x hx
  have hfx : f =ᵐ[(ν₀ x : Measure ℝ)] 0 :=
    (integral_eq_zero_iff_of_nonneg hf₀ (hfint (ν₀ x))).1 hx
  exact mem_ae_iff.mp (hfx.mono fun l hl => (hfz l).1 hl)

private theorem pairing_tendsto (hK : IsCompact K) (hsub : K ⊆ Ω)
    (hφ : FluxCondition Ω φ)
    {ν : ℕ → Family n} {ν₀ : Family n} (hν : ∀ k, WeakMeasurable Ω (ν k))
    (hν₀ : WeakMeasurable Ω ν₀) (hM : 0 < M)
    (hbound : ∀ k, Supported Ω M (ν k))
    (hweak : WeakConverges Ω ν ν₀) (p : ℝ) (ψ : Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Tendsto (fun k => pairing K φ p (ν k) ψ) atTop (𝓝 (pairing K φ p ν₀ ψ)) := by
  have : Nonempty (Icc (-M) M : Set ℝ) := ⟨⟨0, by constructor <;> linarith⟩⟩
  have : IsFiniteMeasure ((volume : Measure (Space n)).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_ne_top
  borelize C(Icc (-M) M, ℝ)
  have hle : (volume : Measure (Space n)).restrict K ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ hsub
  have hb (r : ℕ) : Supported K M (ν r) := (hbound r).filter_mono (ae_mono hle)
  have hb₀ := weakLimit_supported hK hsub hν₀ hbound hweak
  simp_rw [pairing_eq_moment hM hsub hφ (hb _), pairing_eq_moment hM hsub hφ hb₀]
  refine integral_apply_tendsto (fun k x => moment hM (ν k x)) (fun x => moment hM (ν₀ x))
    (fun k c => (hν k (extend hM c)).mono_measure hle)
    (fun c => (hν₀ (extend hM c)).mono_measure hle)
    (fun _ _ => norm_moment_le _ _) (fun _ => norm_moment_le _ _)
    ?_ (fluxMap_int hM hK hsub hφ p ψ hψ)
  intro c g hg
  have hmeas := hK.isClosed.measurableSet
  have hres : ((volume : Measure (Space n)).restrict Ω).restrict K = volume.restrict K := by
    rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
  have hgi : Integrable (K.indicator g) (volume.restrict Ω) := by
    rw [integrable_indicator_iff hmeas]
    simpa [IntegrableOn, hres] using hg
  have hw := hweak (extend hM c) (K.indicator g) hgi
  have heq (τ : Family n) :
      (∫ x in Ω, (∫ l, extend hM c l ∂(τ x : Measure ℝ)) * K.indicator g x) =
        ∫ x in K, moment hM (τ x) c * g x := by
    rw [← hres, ← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [hx, moment]
  simp_rw [heq] at hw
  exact hw

end Flux

private theorem centered : CenteredConvergence := by
  intro n Ω hΩ φ hφ ν ν₀ hν hν₀ hbound hcompact s hs hweak p K hsub hK
  obtain ⟨M, hM, hbounded⟩ := hbound
  let F (k : ℕ) (ψ : {ψ : Space n → ℝ // UnitTest K ψ}) := pairing K φ p (ν k) ψ.val
  let L (ψ : {ψ : Space n → ℝ // UnitTest K ψ}) := pairing K φ p ν₀ ψ.val
  have hn : ∀ δ > (0 : ℝ), ∃ J : Finset ℕ, ∀ k, ∃ j ∈ J,
      ∀ ψ, |F k ψ - F j ψ| ≤ δ := by
    intro δ hδ
    obtain ⟨J, hJ⟩ := hcompact p K hsub hK δ hδ
    refine ⟨J, fun k => ?_⟩
    obtain ⟨j, hj, hh⟩ := hJ k
    exact ⟨j, hj, fun ψ => hh ψ.val ψ.property⟩
  have hp (ψ : {ψ : Space n → ℝ // UnitTest K ψ}) :
      Filter.Tendsto (fun r => F (s r) ψ) Filter.atTop (nhds (L ψ)) :=
    OMA.P_mo_227870.pairing_tendsto hK hsub hφ (fun k => hν (s k)) hν₀ hM
      (fun k => hbounded (s k)) hweak p ψ.val ψ.property.1
  intro ε hε
  filter_upwards [OMA.P_mo_227870.finiteNets_tendsto F L s hn hp ε hε] with r hr ψ hψ
  exact hr ⟨ψ, hψ⟩

private theorem normalizedTest {K : Set (Space 1)}
    {f : Space 1 → ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) :
    ∃ c : ℝ, 0 < c ∧ UnitTest K (c • f) := by
  let J := ∫ x in K, (f x)^2 + ‖fderiv ℝ f x‖^2
  let C := |J| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg J]
  have hJC : J ≤ C ^ 2 := by
    have h₁ : J ≤ C := by dsimp [C]; linarith [le_abs_self J]
    have h₂ : C ≤ C * C := by
      simpa using (mul_le_mul_of_nonneg_left hC₁ hC.le)
    exact h₁.trans (by simpa [pow_two] using h₂)
  let c := C⁻¹
  have hc : 0 < c := inv_pos.mpr hC
  refine ⟨c, hc, hf.const_smul c, (tsupport_smul_subset_right (fun _ => c) f).trans hs, ?_⟩
  have hderiv (x : Space 1) : fderiv ℝ (c • f) x = c • fderiv ℝ f x :=
    fderiv_const_smul (hf.differentiable (by simp) x) c
  calc
    (∫ x in K, ((c • f) x)^2 + ‖fderiv ℝ (c • f) x‖^2)
        = c^2 * J := by
      unfold J
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [Pi.smul_apply, smul_eq_mul, hderiv, norm_smul, Real.norm_of_nonneg hc.le]
      ring
    _ ≤ c^2 * C^2 := mul_le_mul_of_nonneg_left hJC (sq_nonneg _)
    _ = 1 := by rw [← mul_pow]; simp [c, hC.ne']

private theorem rawCounterexample : RawCounterexample := by
  let b : ContDiffBump (0 : Space 1) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let e : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : Space 1 := EuclideanSpace.single 0 1
  let f (x : Space 1) := b x * e x
  let K : Set (Space 1) := Metric.closedBall 0 2
  have hK : IsCompact K := isCompact_closedBall _ _
  have hf : ContDiff ℝ ∞ f := b.contDiff.mul e.contDiff
  have hfs : tsupport f ⊆ K :=
    tsupport_mul_subset_left.trans (by rw [b.tsupport_eq])
  have heq : f =ᶠ[𝓝 (0 : Space 1)] e := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x = 1 at hx
    simp [f, hx]
  have hdf : fderiv ℝ f 0 = e := heq.fderiv_eq.trans e.fderiv
  obtain ⟨c, hc, htest⟩ := normalizedTest hf hfs
  let ψ : Space 1 → ℝ := c • f
  let q (x : Space 1) := fderiv ℝ ψ x v
  have hq : Continuous q :=
    (continuous_eval_const v).comp (htest.1.continuous_fderiv (by simp))
  have hq0 : q 0 = c := by
    change fderiv ℝ (c • f) 0 v = c
    rw [fderiv_const_smul (hf.differentiable (by simp) 0), hdf]
    simp [e, v]
  have hqoff : ∀ x ∉ K, q x = 0 := by
    intro x hx
    change fderiv ℝ ψ x v = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (htest.2.1 h)), zero_apply]
  have hpositive : 0 < ∫ x in K, (q x)^2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hqoff x hx])]
    exact (hq.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro hK fun x hx => by simp [hqoff x hx])
      (fun x => sq_nonneg (q x)) (show q 0 ^ 2 ≠ 0 by rw [hq0]; exact pow_ne_zero _ hc.ne')
  let φ (x : Space 1) (l : ℝ) : Space 1 := (l * q x) • v
  let ρ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  let ν : Family 1 := fun _ => ρ
  have hflux : FluxCondition univ φ := by
    refine ⟨fun l => ?_, Eventually.of_forall fun x => ?_, fun M hM => ?_⟩
    · exact ((continuous_const.mul hq).smul continuous_const).aemeasurable
    · exact ((continuous_id.mul continuous_const).smul continuous_const)
    · let a (x : Space 1) := M * |q x| * ‖v‖
      have ha : Continuous a := (continuous_const.mul hq.abs).mul continuous_const
      have haS : HasCompactSupport a := HasCompactSupport.intro hK fun x hx => by
        simp [a, hqoff x hx]
      refine ⟨a, fun J _ _ =>
        (ha.memLp_of_hasCompactSupport (μ := volume) haS).mono_measure Measure.restrict_le_self,
        Eventually.of_forall fun x l hl => ?_⟩
      calc
        ‖φ x l‖ = |l| * |q x| * ‖v‖ := by simp [φ, norm_smul, Real.norm_eq_abs]
        _ ≤ a x := by
          dsimp [a]
          gcongr
          exact abs_le.mpr hl
  have hms : WeakMeasurable univ ν := by
    intro g
    change AEMeasurable (fun _ : Space 1 => ∫ l, g l ∂(ρ : Measure ℝ)) (volume.restrict univ)
    exact aemeasurable_const
  have hb : Supported univ 1 ν := by
    apply Eventually.of_forall
    intro x
    change Measure.dirac (1 : ℝ) (Icc (-1) 1)ᶜ = 0
    rw [Measure.dirac_apply' 1 measurableSet_Icc.compl]
    simp
  have hp : Precompact univ φ (fun _ => ν) := by
    classical
    intro p L hL hLc ε hε
    exact ⟨{0}, fun _ => ⟨0, by simp, fun _ _ => by simpa using hε.le⟩⟩
  refine ⟨univ, φ, ν, isOpen_univ, hflux, hms, ⟨1, zero_lt_one, hb⟩, hp,
    0, K, ψ, subset_univ _, hK, htest, ?_⟩
  have hid : pairing K φ 0 ν ψ = -(∫ x in K, (q x)^2) := by
    rw [pairing, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    change (∫ l, -(fderiv ℝ ψ x (φ x (max 0 l) - φ x 0))
      ∂Measure.dirac (1 : ℝ)) = -(q x)^2
    rw [integral_dirac]
    norm_num [φ, q, pow_two]
  rw [hid]
  exact neg_ne_zero.mpr hpositive.ne'

end OMA.P_mo_227870

theorem OMA.solution : type_of% @OMA.S_mo_227870.main :=
  ⟨OMA.P_mo_227870.rawCounterexample, OMA.P_mo_227870.centered⟩
