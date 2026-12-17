import OMAStatements.S_mo_348715

open OMA.S_mo_348715
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace OMA.P_mo_348715

section

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

def C (F : Finset (countableBasis E)) : Set E := ⋂ b ∈ F, ((b : Set E))ᶜ

lemma C_closed (F : Finset (countableBasis E)) : IsClosed (C F) :=
  isClosed_biInter fun b _ => (isOpen_of_mem_countableBasis b.2).isClosed_compl

noncomputable def g (i : Finset (countableBasis E) × ℕ) : E →ᵇ ℝ :=
  ⟨⟨fun x => (((C_closed i.1).apprSeq i.2 x : ℝ≥0) : ℝ),
    NNReal.continuous_coe.comp ((C_closed i.1).apprSeq i.2).continuous⟩,
    ((C_closed i.1).apprSeq i.2).map_bounded'⟩

lemma g_apply (i : Finset (countableBasis E) × ℕ) (x : E) :
    g i x = (((C_closed i.1).apprSeq i.2 x : ℝ≥0) : ℝ) := rfl

lemma g_nonneg (i : Finset (countableBasis E) × ℕ) (x : E) : 0 ≤ g i x := by
  rw [g_apply]; exact NNReal.coe_nonneg _

lemma g_le_one (i : Finset (countableBasis E) × ℕ) (x : E) : g i x ≤ 1 := by
  rw [g_apply]
  exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one (C_closed i.1) i.2 x

lemma sep {μ ν : ProbabilityMeasure E}
    (h : ∀ i, ∫ x, g i x ∂(μ : Measure E) = ∫ x, g i x ∂(ν : Measure E)) : μ = ν := by
  classical
  have hl : ∀ i : Finset (countableBasis E) × ℕ,
      ∫⁻ x, (((C_closed i.1).apprSeq i.2 x : ℝ≥0) : ℝ≥0∞) ∂(μ : Measure E)
        = ∫⁻ x, (((C_closed i.1).apprSeq i.2 x : ℝ≥0) : ℝ≥0∞)
            ∂(ν : Measure E) := by
    intro i
    have e : ∀ ρ : ProbabilityMeasure E,
        ∫⁻ x, (((C_closed i.1).apprSeq i.2 x : ℝ≥0) : ℝ≥0∞) ∂(ρ : Measure E)
          = ENNReal.ofReal (∫ x, g i x ∂(ρ : Measure E)) := by
      intro ρ
      rw [ofReal_integral_eq_lintegral_ofReal ((g i).integrable _)
        (Eventually.of_forall fun x => g_nonneg i x)]
      simp only [g_apply, ENNReal.ofReal_coe_nnreal]
    rw [e μ, e ν, h i]
  have key : ∀ F, (μ : Measure E) (C F) = (ν : Measure E) (C F) := by
    intro F
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (C_closed F) (μ : Measure E)
    have h2 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (C_closed F) (ν : Measure E)
    exact tendsto_nhds_unique (Tendsto.congr (fun n => hl (F, n)) h1) h2
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (range C) ?_ ?_ ?_ ?_
  · apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := E), (isBasis_countableBasis E).borel_eq_generateFrom]
      refine MeasurableSpace.generateFrom_le fun b hb => ?_
      have hC : C ({⟨b, hb⟩} : Finset (countableBasis E)) = bᶜ := by simp [C]
      have hm : MeasurableSet[MeasurableSpace.generateFrom (range C)]
          (C ({⟨b, hb⟩} : Finset (countableBasis E)))ᶜ :=
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self _)).compl
      rwa [hC, compl_compl] at hm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨F, rfl⟩
      exact (C_closed F).measurableSet
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
    refine ⟨F ∪ G, ?_⟩
    ext x
    simp [C, or_imp, forall_and]
  · rintro _ ⟨F, rfl⟩
    exact key F
  · simp

lemma int_mix (f : E →ᵇ ℝ) (a b : ℝ≥0) (hab : a + b = 1) (μ ν : ProbabilityMeasure E) :
    ∫ x, f x ∂((mixture a b hab μ ν : ProbabilityMeasure E) : Measure E)
      = (a : ℝ) * ∫ x, f x ∂(μ : Measure E) + (b : ℝ) * ∫ x, f x ∂(ν : Measure E) := by
  show ∫ x, f x ∂((a : ℝ≥0∞) • (μ : Measure E) + (b : ℝ≥0∞) • (ν : Measure E)) = _
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.coe_ne_top)
    ((f.integrable _).smul_measure ENNReal.coe_ne_top), integral_smul_measure,
    integral_smul_measure]
  simp

noncomputable def coord (e : ℕ → Finset (countableBasis E) × ℕ) (n : ℕ)
    (μ : ProbabilityMeasure E) : ℝ :=
  (1 / 2 : ℝ) ^ n * ∫ x, g (e n) x ∂(μ : Measure E)

lemma coord_sq (e : ℕ → Finset (countableBasis E) × ℕ) (n : ℕ) (μ : ProbabilityMeasure E) :
    (coord e n μ) ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
  have hI : ‖∫ x, g (e n) x ∂(μ : Measure E)‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := (μ : Measure E)) (C := 1)
      (f := fun x => g (e n) x) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [g_nonneg (e n) x], g_le_one (e n) x⟩)
    simpa using this
  have hI2 : (∫ x, g (e n) x ∂(μ : Measure E)) ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs] at hI
    exact (sq_le_one_iff_abs_le_one _).2 hI
  have hc0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hc1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold coord
  rw [mul_pow]
  have : ((1 / 2 : ℝ) ^ n) ^ 2 * (∫ x, g (e n) x ∂(μ : Measure E)) ^ 2
      ≤ ((1 / 2 : ℝ) ^ n) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hI2 (by positivity)
  nlinarith

lemma coord_cont (e : ℕ → Finset (countableBasis E) × ℕ) (n : ℕ) :
    Continuous (coord e n) :=
  continuous_const.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)

lemma memT (e : ℕ → Finset (countableBasis E) × ℕ) (μ : ProbabilityMeasure E) :
    Memℓp (fun n => coord e n μ) 2 := by
  apply memℓp_gen
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => coord_sq e n μ)
    summable_geometric_two

noncomputable def T (e : ℕ → Finset (countableBasis E) × ℕ) (μ : ProbabilityMeasure E) :
    lp (fun _ : ℕ => ℝ) 2 :=
  ⟨fun n => coord e n μ, memT e μ⟩

lemma T_apply (e : ℕ → Finset (countableBasis E) × ℕ) (μ : ProbabilityMeasure E) (n : ℕ) :
    (T e μ : ℕ → ℝ) n = coord e n μ := rfl

lemma norm_T (e : ℕ → Finset (countableBasis E) × ℕ) (μ ν : ProbabilityMeasure E) :
    ‖T e μ - T e ν‖ = Real.sqrt (∑' n, (coord e n μ - coord e n ν) ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp (T e μ - T e ν)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at h
  simp_rw [Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, T_apply, Real.norm_eq_abs, sq_abs] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma diff_sq (e : ℕ → Finset (countableBasis E) × ℕ) (n : ℕ) (μ ν : ProbabilityMeasure E) :
    ‖(coord e n μ - coord e n ν) ^ 2‖ ≤ 4 * (1 / 2 : ℝ) ^ n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := coord_sq e n μ
  have h2 := coord_sq e n ν
  nlinarith [sq_nonneg (coord e n μ + coord e n ν)]

lemma T_cont (e : ℕ → Finset (countableBasis E) × ℕ) : Continuous (T e) := by
  rw [continuous_iff_continuousAt]
  intro μ0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun μ => Real.sqrt (∑' n, (coord e n μ - coord e n μ0) ^ 2) :=
    (continuous_tsum (fun n => ((coord_cont e n).sub continuous_const).pow 2)
      (summable_geometric_two.mul_left 4) (fun n μ => diff_sq e n μ μ0)).sqrt
  have h := hc.tendsto μ0
  have h0 : Real.sqrt (∑' n, (coord e n μ0 - coord e n μ0) ^ 2) = 0 := by simp
  rw [h0] at h
  exact h.congr fun μ => (norm_T e μ μ0).symm

lemma T_inj (e : ℕ → Finset (countableBasis E) × ℕ) (he : Function.Surjective e) :
    Function.Injective (T e) := by
  intro μ ν h
  apply sep
  intro i
  obtain ⟨n, rfl⟩ := he i
  have h1 : coord e n μ = coord e n ν := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ℕ → ℝ) n) h
  unfold coord at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1

lemma T_mix (e : ℕ → Finset (countableBasis E) × ℕ) (a b : ℝ≥0) (hab : a + b = 1)
    (μ ν : ProbabilityMeasure E) :
    T e (mixture a b hab μ ν) = (a : ℝ) • T e μ + (b : ℝ) • T e ν := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, T_apply]
  unfold coord
  rw [int_mix]
  ring

end

end OMA.P_mo_348715

open OMA.P_mo_348715 in
theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  intro E _ _ _ _ _
  have : Countable (countableBasis E) := (countable_countableBasis E).to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (countableBasis E) × ℕ)
  refine ⟨MetricSpace.induced (T e) (T_inj e he) inferInstance, ?_⟩
  intro d
  refine ⟨?_, ?_⟩
  · show Continuous fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      dist (T e p.1) (T e p.2)
    exact ((T_cont e).comp continuous_fst).dist ((T_cont e).comp continuous_snd)
  · intro Q θ hQne hQk hQc
    have hconv : Convex ℝ (T e '' Q) := by
      rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ s t hs ht hst
      have hab : (⟨s, hs⟩ : ℝ≥0) + ⟨t, ht⟩ = 1 := NNReal.eq hst
      exact ⟨mixture ⟨s, hs⟩ ⟨t, ht⟩ hab μ ν, hQc hμ hν _ _ hab, T_mix e _ _ hab μ ν⟩
    obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex (hQne.image (T e))
      (hQk.image (T_cont e)).isComplete hconv (T e θ)
    obtain ⟨p, hpQ, rfl⟩ := hvK
    have hin := (norm_eq_iInf_iff_real_inner_le_zero hconv ⟨p, hpQ, rfl⟩).1 hv
    refine ⟨p, hpQ, fun μ hμ => ?_⟩
    have h1 := hin (T e μ) ⟨μ, hμ, rfl⟩
    show dist (T e p) (T e θ) ^ 2 + dist (T e μ) (T e p) ^ 2 ≤ dist (T e μ) (T e θ) ^ 2
    have key := norm_sub_sq_real (T e μ - T e p) (T e θ - T e p)
    rw [sub_sub_sub_cancel_right] at key
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (T e p) (T e θ), key,
      real_inner_comm]
    linarith
