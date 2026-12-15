import OMAStatements.S_arxiv_2408_04513

open OMA.S_arxiv_2408_04513
open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Topology

namespace OMA.P_arxiv_2408_04513

noncomputable def coord : Space 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

noncomputable def coordM : Space 1 ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

lemma coord_volume : MeasurePreserving coordM volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

noncomputable def domain : Set (Space 1) := coord ⁻¹' Ioo (-1) 2

lemma domain_open : IsOpen domain :=
  isOpen_Ioo.preimage coord.continuous

lemma domain_volume :
    MeasurePreserving coordM.symm (volume.restrict (Ioo (-1) 2))
      (volume.restrict domain) := by
  have h := coord_volume.restrict_preimage (s := Ioo (-1 : ℝ) 2) measurableSet_Ioo
  exact h.symm coordM

lemma pairing_scalar (φ : Space 1 → ℝ) (hφ : Differentiable ℝ φ)
    (t : ℝ) (v : Space 1) :
    pairing φ (coord.symm t) v = v 0 * deriv (fun r => φ (coord.symm r)) t := by
  have hline : HasDerivAt (fun r => coord.symm r) (coord.symm 1) t :=
    coord.symm.toContinuousLinearMap.hasFDerivAt.hasDerivAt
  have h := (hφ (coord.symm t)).hasFDerivAt.comp_hasDerivAt t hline
  have hone : coord.symm 1 = Pi.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [coord]
  change HasDerivAt (fun r => φ (coord.symm r)) _ t at h
  rw [h.deriv, hone]
  simp [pairing]

lemma deriv_interval (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ t in Ioo (-1 : ℝ) 2, deriv f t) = f 2 - f (-1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 2)]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hf.differentiable (by simp) t)
    ((hf.continuous_deriv (by simp)).intervalIntegrable _ _)

lemma local_constant (u : Fields domain)
    (hu : (fun x => u x) =ᵐ[volume.restrict domain] (fun _ => (1 : Space 1))) :
    Solenoidal u := by
  intro φ hφ _ hs
  calc
    _ = ∫ x, pairing φ x (1 : Space 1) ∂(volume.restrict domain) := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    _ = ∫ t in Ioo (-1 : ℝ) 2, deriv (fun r => φ (coord.symm r)) t := by
      rw [← domain_volume.integral_comp' (fun x => pairing φ x (1 : Space 1))]
      congr 1 with t
      change pairing φ (coord.symm t) 1 = _
      simpa using pairing_scalar φ (hφ.differentiable (by simp)) t 1
    _ = 0 := by
      have hcomp : ContDiff ℝ ∞ (fun r => φ (coord.symm r)) :=
        hφ.comp coord.symm.contDiff
      rw [deriv_interval _ hcomp]
      have hzero (r : ℝ) (hr : r ∉ Ioo (-1 : ℝ) 2) : φ (coord.symm r) = 0 := by
        by_contra h
        apply hr
        have hm := hs (subset_tsupport _ (show coord.symm r ∈ support φ from h))
        simpa [domain] using hm
      rw [hzero 2 (by norm_num), hzero (-1) (by norm_num), sub_self]

noncomputable def stepDeriv : ℝ → ℝ := deriv Real.smoothTransition

lemma step_smooth : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

lemma stepDeriv_zero (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : stepDeriv t = 0 := by
  have hc : t < 0 ∨ 1 < t := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    exact ht
  rcases hc with hl | hr
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hl] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    simpa [stepDeriv] using he.deriv_eq
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
    simpa [stepDeriv] using he.deriv_eq

lemma stepDeriv_cont : Continuous stepDeriv :=
  step_smooth.continuous_deriv (by simp)

lemma stepDeriv_bound : ∃ C : ℝ, ∀ t, ‖stepDeriv t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    stepDeriv_cont.continuousOn (s := Icc (0 : ℝ) 1)
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [stepDeriv_zero t ht, norm_zero]
    exact le_max_right _ _

/-- Subtract a translated smooth step so that the test has compact support. -/
lemma translated_test (v : Fields (Set.univ : Set (Space 1))) (hv : Solenoidal v) (k : ℕ) :
    (∫ t, v (coord.symm t) 0 * (stepDeriv t - stepDeriv (t - k))) = 0 := by
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition t - Real.smoothTransition (t - k)
  have hψ : ContDiff ℝ ∞ ψ :=
    step_smooth.sub (step_smooth.comp (by fun_prop))
  have hc : HasCompactSupport ψ := by
    apply isCompact_Icc.of_isClosed_subset (s := Icc (0 : ℝ) ((k : ℝ) + 1)) isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    apply ht
    change ψ t = 0
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rcases (show t < 0 ∨ (k : ℝ) + 1 < t by
      simpa only [mem_Icc, not_and_or, not_le] using h) with hl | hr
    · unfold ψ
      rw [Real.smoothTransition.zero_of_nonpos hl.le,
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
    · unfold ψ
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hglobal := hv (fun x => ψ (coord x)) (hψ.comp coord.contDiff)
    (hc.comp_homeomorph coord.toHomeomorph) (subset_univ _)
  have hvol : (∫ x, pairing (fun x => ψ (coord x)) x (v x) ∂volume) = 0 := by
    simpa only [Measure.restrict_univ] using hglobal
  rw [← (coord_volume.symm coordM).integral_comp'] at hvol
  have hderiv (t : ℝ) : deriv ψ t = stepDeriv t - stepDeriv (t - k) := by
    have hd := step_smooth.differentiable (by simp)
    have hshift := (hd (t - k)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const (k : ℝ))
    have hdiff := (hd t).hasDerivAt.sub hshift
    change HasDerivAt ψ (stepDeriv t - stepDeriv (t - k) * 1) t at hdiff
    simpa only [mul_one] using hdiff.deriv
  convert hvol using 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show coordM.symm t = coord.symm t from rfl,
    pairing_scalar (fun x => ψ (coord x)) ((hψ.comp coord.contDiff).differentiable (by simp))]
  have hfun : (fun r => ψ (coord (coord.symm r))) = ψ := by
    funext r
    rw [coord.apply_symm_apply]
  rw [hfun, hderiv]

/-- The translated term tends to zero because the extended field is integrable. -/
lemma global_integral_zero (v : Fields (Set.univ : Set (Space 1))) (hv : Solenoidal v) :
    (∫ t, v (coord.symm t) 0 * stepDeriv t) = 0 := by
  let g : ℝ → ℝ := fun t => v (coord.symm t) 0
  have hvint : Integrable (fun x => v x) (volume : Measure (Space 1)) := by
    simpa only [Measure.restrict_univ] using L1.integrable_coeFn v
  have hg : Integrable g := (coord_volume.symm coordM).integrable_comp_of_integrable
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).integrable_comp hvint)
  obtain ⟨C, hC⟩ := stepDeriv_bound
  have hint : Integrable (fun t => g t * stepDeriv t) :=
    hg.mul_bdd stepDeriv_cont.aestronglyMeasurable (Eventually.of_forall hC)
  have hshift (k : ℕ) : Integrable (fun t => g t * stepDeriv (t - k)) :=
    hg.mul_bdd (stepDeriv_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun t => hC (t - k))
  have hsame (k : ℕ) :
      (∫ t, g t * stepDeriv (t - k)) = ∫ t, g t * stepDeriv t := by
    have h := translated_test v hv k
    change (∫ t, g t * (stepDeriv t - stepDeriv (t - k))) = 0 at h
    simp_rw [mul_sub] at h
    rw [integral_sub hint (hshift k)] at h
    exact (sub_eq_zero.mp h).symm
  have hlim : Tendsto (fun k : ℕ => ∫ t, g t * stepDeriv (t - k)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun k t => g t * stepDeriv (t - (k : ℕ))) (f := fun _ => (0 : ℝ))
      (fun t => ‖g t‖ * C) (fun k => (hshift k).aestronglyMeasurable) (hg.norm.mul_const C)
      (fun k => Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (t - k)) (norm_nonneg _)) ?_
    · simpa using h
    · filter_upwards [] with t
      have he : (fun k : ℕ => g t * stepDeriv (t - k)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)] with k hk
        have hn : t - (k : ℝ) ∉ Icc (0 : ℝ) 1 := fun hm => by linarith [hm.1]
        rw [stepDeriv_zero _ hn, mul_zero]
      exact tendsto_const_nhds.congr' he.symm
  simp_rw [hsame] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds |>.symm

lemma local_integral_one (v : Fields (Set.univ : Set (Space 1)))
    (hv : (fun x => v x) =ᵐ[volume.restrict domain] (fun _ => (1 : Space 1))) :
    (∫ t, v (coord.symm t) 0 * stepDeriv t) = 1 := by
  have ha : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 2)), v (coord.symm t) = 1 := by
    rw [← domain_volume.map_eq] at hv
    exact (coordM.symm.measurableEmbedding.ae_map_iff.mp hv)
  calc
    _ = ∫ t in Ioo (-1 : ℝ) 2, v (coord.symm t) 0 * stepDeriv t := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1 with t
      by_cases ht : t ∈ Ioo (-1 : ℝ) 2
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, stepDeriv_zero t (fun hm => ht ⟨by linarith [hm.1],
          by linarith [hm.2]⟩), mul_zero]
    _ = ∫ t in Ioo (-1 : ℝ) 2, stepDeriv t := by
      apply integral_congr_ae
      filter_upwards [ha] with t ht
      simp [ht]
    _ = 1 := by
      rw [stepDeriv, deriv_interval _ step_smooth,
        Real.smoothTransition.one_of_one_le (by norm_num),
        Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]

end OMA.P_arxiv_2408_04513

open OMA.P_arxiv_2408_04513

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_04513.main) := by
  intro h
  have hne : domain.Nonempty := ⟨coord.symm 0, by simp [domain]⟩
  have hb : Bornology.IsBounded domain := by
    apply (coord.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc (a := (-1 : ℝ)) (b := 2))).isBounded.subset
    exact preimage_mono Ioo_subset_Icc_self
  have hc : Convex ℝ domain := (convex_Ioo (-1 : ℝ) 2).linear_preimage coord.toLinearMap
  obtain ⟨E, hE, hpres⟩ := h 1 (by decide) domain hne domain_open hb hc
  let : IsFiniteMeasure (volume.restrict domain) := by
    constructor
    rw [← domain_volume.map_eq, Measure.map_apply domain_volume.measurable MeasurableSet.univ]
    exact measure_lt_top (volume.restrict (Ioo (-1 : ℝ) 2)) Set.univ
  let u : Fields domain := Lp.const 1 (volume.restrict domain) (1 : Space 1)
  have hu : (fun x => u x) =ᵐ[volume.restrict domain] (fun _ => (1 : Space 1)) :=
    Lp.coeFn_const ..
  have hz := global_integral_zero (E u) (hpres u (local_constant u hu))
  have ho := local_integral_one (E u) ((hE u).trans hu)
  rw [hz] at ho
  exact zero_ne_one ho
