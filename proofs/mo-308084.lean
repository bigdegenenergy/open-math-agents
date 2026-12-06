import OMAStatements.S_mo_308084
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.UniformIntegrable

open OMA.S_mo_308084

namespace OMA.P_mo_308084

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

noncomputable def dyadicCeil (n : ℕ) (x : ℝ≥0) : ℝ≥0 :=
  (Nat.ceil ((2 : ℝ≥0) ^ n * x) : ℝ≥0) / (2 : ℝ≥0) ^ n

lemma le_dyadicCeil (n : ℕ) (x : ℝ≥0) : x ≤ dyadicCeil n x := by
  unfold dyadicCeil
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  rw [le_div_iff₀ hpos, mul_comm]
  exact Nat.le_ceil _

lemma dyadicCeil_le_add (n : ℕ) (x : ℝ≥0) :
    dyadicCeil n x ≤ x + 1 / (2 : ℝ≥0) ^ n := by
  unfold dyadicCeil
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne', mul_comm x]
  have hlt : ((Nat.ceil ((2 : ℝ≥0) ^ n * x) : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n * x + 1 := by
    exact Nat.ceil_lt_add_one bot_le
  exact hlt.le

lemma dyadicCeil_le_add_one (n : ℕ) (x : ℝ≥0) : dyadicCeil n x ≤ x + 1 := by
  refine (dyadicCeil_le_add n x).trans (add_le_add le_rfl ?_)
  have h1 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := one_le_pow₀ (by norm_num)
  exact div_le_one_of_le₀ h1 bot_le

lemma tendsto_dyadicCeil (x : ℝ≥0) :
    Tendsto (fun n => dyadicCeil n x) atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => le_dyadicCeil n x) (fun n => dyadicCeil_le_add n x)
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
    have hinv : (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) = fun n => ((2 : ℝ≥0)⁻¹) ^ n := by
      ext n
      rw [one_div, inv_pow]
    rw [hinv]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (by norm_num)
  simpa using tendsto_const_nhds.add h0

lemma isStoppingTime_dyadicCeil {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (liftTime τ)) (n : ℕ) :
    IsStoppingTime F (liftTime (fun ω => dyadicCeil n (τ ω))) := by
  intro u
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  let u' : ℝ≥0 := (Nat.floor ((2 : ℝ≥0) ^ n * u) : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hu' : u' ≤ u := by
    change (Nat.floor ((2 : ℝ≥0) ^ n * u) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ u
    rw [div_le_iff₀ hpos, mul_comm]
    exact Nat.floor_le bot_le
  have hset : {ω | liftTime (fun ω => dyadicCeil n (τ ω)) ω ≤ (u : WithTop ℝ≥0)} =
      {ω | liftTime τ ω ≤ (u' : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_setOf_eq, liftTime, WithTop.coe_le_coe]
    unfold dyadicCeil
    rw [div_le_iff₀ hpos, mul_comm u]
    have hiff : (Nat.ceil ((2 : ℝ≥0) ^ n * τ ω) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * u ↔
        Nat.ceil ((2 : ℝ≥0) ^ n * τ ω) ≤ Nat.floor ((2 : ℝ≥0) ^ n * u) :=
      (Nat.le_floor_iff bot_le).symm
    rw [hiff, Nat.ceil_le]
    change (2 : ℝ≥0) ^ n * τ ω ≤ (Nat.floor ((2 : ℝ≥0) ^ n * u) : ℝ≥0) ↔
      τ ω ≤ (Nat.floor ((2 : ℝ≥0) ^ n * u) : ℝ≥0) / (2 : ℝ≥0) ^ n
    rw [le_div_iff₀ hpos, mul_comm]
  rw [hset]
  exact F.mono hu' _ (hτ u')

lemma countable_range_dyadicCeil (τ : Ω → ℝ≥0) (n : ℕ) :
    (Set.range (fun ω => dyadicCeil n (τ ω))).Countable := by
  refine (Set.countable_range (fun k : ℕ => (k : ℝ≥0) / (2 : ℝ≥0) ^ n)).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨Nat.ceil ((2 : ℝ≥0) ^ n * τ ω), rfl⟩

lemma countable_range_liftTime_dyadicCeil (τ : Ω → ℝ≥0) (n : ℕ) :
    (Set.range (liftTime (fun ω => dyadicCeil n (τ ω)))).Countable := by
  have h : Set.range (liftTime (fun ω => dyadicCeil n (τ ω))) =
      ((↑) : ℝ≥0 → WithTop ℝ≥0) '' Set.range (fun ω => dyadicCeil n (τ ω)) := by
    ext x
    simp [liftTime]
  rw [h]
  exact (countable_range_dyadicCeil τ n).image _

lemma stronglyMeasurable_comp_stoppingTime {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted F X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (liftTime τ)) :
    StronglyMeasurable[hτ.measurableSpace] (fun ω => X (τ ω) ω) := by
  have hprog : IsStronglyProgressive F X := hX.isStronglyProgressive_of_continuous hcont
  have hmeas : Measurable[hτ.measurableSpace] (stoppedValue X (liftTime τ)) :=
    measurable_stoppedValue hprog hτ
  have heq : stoppedValue X (liftTime τ) = fun ω => X (τ ω) ω := by
    ext ω
    rfl
  rw [heq] at hmeas
  exact hmeas.stronglyMeasurable

lemma stoppedValue_ae_eq_condExp_of_countable {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {G : Ω → ℝ}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (liftTime τ))
    (hcnt : (Set.range (liftTime τ)).Countable)
    (hX_eq : ∀ u ∈ Set.range τ, X u =ᵐ[P] P[G | F u]) :
    (fun ω => X (τ ω) ω) =ᵐ[P] P[G | hτ.measurableSpace] := by
  have huniv : (Set.univ : Set Ω) = ⋃ i ∈ Set.range (liftTime τ), {x | liftTime τ x = i} := by
    ext x
    simp
  nth_rw 1 [← Measure.restrict_univ (μ := P)]
  rw [huniv, ae_eq_restrict_biUnion_iff _ hcnt]
  rintro i ⟨ω₀, rfl⟩
  set u : ℝ≥0 := τ ω₀
  have h1 : P[G | hτ.measurableSpace] =ᵐ[P.restrict {x | liftTime τ x = (u : WithTop ℝ≥0)}]
      P[G | F u] := by
    refine condExp_ae_eq_restrict_of_measurableSpace_eq_on hτ.measurableSpace_le (F.le u)
      (hτ.measurableSet_eq' u) fun s => ?_
    rw [Set.inter_comm _ s, IsStoppingTime.measurableSet_inter_eq_iff]
  have h2 : (fun ω => X (τ ω) ω) =ᵐ[P.restrict {x | liftTime τ x = (u : WithTop ℝ≥0)}] X u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (F.le u _ (hτ.measurableSet_eq u))]
    refine Eventually.of_forall fun x hx => ?_
    have hxu : τ x = u := WithTop.coe_eq_coe.mp hx
    simp [hxu]
  exact h2.trans (Filter.EventuallyEq.trans (ae_restrict_of_ae (hX_eq u ⟨ω₀, rfl⟩)) h1.symm)

lemma stoppedValue_ae_eq_condExp_of_continuous {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted F X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {G : Ω → ℝ} (hG : Integrable G P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (liftTime τ))
    (hX_eq : ∀ n, ∀ u ∈ Set.range (fun ω => dyadicCeil n (τ ω)), X u =ᵐ[P] P[G | F u]) :
    (fun ω => X (τ ω) ω) =ᵐ[P] P[G | hτ.measurableSpace] := by
  let τn : ℕ → Ω → ℝ≥0 := fun n ω => dyadicCeil n (τ ω)
  have hτn : ∀ n, IsStoppingTime F (liftTime (τn n)) := fun n => isStoppingTime_dyadicCeil hτ n
  have hτ_le : ∀ n ω, liftTime τ ω ≤ liftTime (τn n) ω := fun n ω =>
    WithTop.coe_le_coe.2 (le_dyadicCeil n (τ ω))
  have hseq_ae : ∀ n, (fun ω => X (τn n ω) ω) =ᵐ[P] P[G | (hτn n).measurableSpace] := fun n =>
    stoppedValue_ae_eq_condExp_of_countable (hτn n) (countable_range_liftTime_dyadicCeil τ n)
      (hX_eq n)
  have hUI_ce : UniformIntegrable (fun n => P[G | (hτn n).measurableSpace]) 1 P :=
    hG.uniformIntegrable_condExp (fun n => (hτn n).measurableSpace_le)
  have hUI : UniformIntegrable (fun n => fun ω => X (τn n ω) ω) 1 P :=
    hUI_ce.ae_eq (fun n => (hseq_ae n).symm)
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n => X (τn n ω) ω) atTop (𝓝 (X (τ ω) ω)) :=
    Eventually.of_forall fun ω => (hcont ω).continuousAt.tendsto.comp (tendsto_dyadicCeil (τ ω))
  have hmem : MemLp (fun ω => X (τ ω) ω) 1 P := hUI.memLp_of_ae_tendsto htend
  have hint : Integrable (fun ω => X (τ ω) ω) P := memLp_one_iff_integrable.mp hmem
  have hL1 : Tendsto (fun n => eLpNorm ((fun ω => X (τn n ω) ω) - (fun ω => X (τ ω) ω)) 1 P)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => hUI.aestronglyMeasurable n) hmem hUI.unifIntegrable htend
  have hmeas_τ : StronglyMeasurable[hτ.measurableSpace] (fun ω => X (τ ω) ω) :=
    stronglyMeasurable_comp_stoppingTime hX hcont hτ
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hG
    (fun s _ _ => hint.integrableOn) ?_ hmeas_τ.aestronglyMeasurable
  intro s hs _
  have hs_n : ∀ n, MeasurableSet[(hτn n).measurableSpace] s := fun n =>
    hτ.measurableSpace_mono (hτn n) (hτ_le n) _ hs
  have hset_n : ∀ n, ∫ ω in s, X (τn n ω) ω ∂P = ∫ ω in s, G ω ∂P := fun n => by
    rw [setIntegral_congr_ae (hτ.measurableSpace_le _ hs)
      ((hseq_ae n).mono fun ω hω _ => hω)]
    exact setIntegral_condExp (hτn n).measurableSpace_le hG (hs_n n)
  have hL1_s : Tendsto (fun n => eLpNorm ((fun ω => X (τn n ω) ω) - (fun ω => X (τ ω) ω)) 1
      (P.restrict s)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => bot_le) (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have htend_int : Tendsto (fun n => ∫ ω in s, X (τn n ω) ω ∂P) atTop
      (𝓝 (∫ ω in s, X (τ ω) ω ∂P)) := by
    refine tendsto_integral_of_L1 (fun ω => X (τ ω) ω) hint.aestronglyMeasurable.restrict
      (Eventually.of_forall fun n =>
        (memLp_one_iff_integrable.mp (hUI.memLp n)).integrableOn) ?_
    simpa [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] using hL1_s
  have hconst : Tendsto (fun n => ∫ ω in s, X (τn n ω) ω ∂P) atTop (𝓝 (∫ ω in s, G ω ∂P)) := by
    simp_rw [hset_n]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend_int hconst

lemma part2 {P : Measure Ω} [IsFiniteMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X F P) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω))
    (hbdd : ∀ t, ∃ b, ∀ ω, C t ω ≤ b) :
    Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P := by
  let G := clockFiltration F C hC hmono
  refine ⟨fun t => stronglyMeasurable_comp_stoppingTime hX.stronglyAdapted hcont (hC t), ?_⟩
  intro s t hst
  obtain ⟨b, hb⟩ := hbdd t
  have hbs : ∀ ω, C s ω ≤ b := fun ω => (hmono ω hst).trans (hb ω)
  have hXt : (fun ω => X (C t ω) ω) =ᵐ[P] P[X (b + 1) | G t] := by
    refine stoppedValue_ae_eq_condExp_of_continuous hX.stronglyAdapted hcont (hX.integrable (b + 1))
      (hC t) ?_
    rintro n u ⟨ω, rfl⟩
    have hu : dyadicCeil n (C t ω) ≤ b + 1 :=
      (dyadicCeil_le_add_one n (C t ω)).trans (add_le_add (hb ω) le_rfl)
    exact (hX.condExp_ae_eq hu).symm
  have hXs : (fun ω => X (C s ω) ω) =ᵐ[P] P[X (b + 1) | G s] := by
    refine stoppedValue_ae_eq_condExp_of_continuous hX.stronglyAdapted hcont (hX.integrable (b + 1))
      (hC s) ?_
    rintro n u ⟨ω, rfl⟩
    have hu : dyadicCeil n (C s ω) ≤ b + 1 :=
      (dyadicCeil_le_add_one n (C s ω)).trans (add_le_add (hbs ω) le_rfl)
    exact (hX.condExp_ae_eq hu).symm
  exact (condExp_congr_ae hXt).trans
    ((condExp_condExp_of_le (G.mono hst) (G.le t)).trans hXs.symm)

lemma part3 {P : Measure Ω} [IsFiniteMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted F X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (G0 : Ω → ℝ) (hG0 : Integrable G0 P) (hX_eq : ∀ u, X u =ᵐ[P] P[G0 | F u])
    (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω)) :
    Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P := by
  let G := clockFiltration F C hC hmono
  refine ⟨fun t => stronglyMeasurable_comp_stoppingTime hX hcont (hC t), ?_⟩
  intro s t hst
  have hXt : (fun ω => X (C t ω) ω) =ᵐ[P] P[G0 | G t] :=
    stoppedValue_ae_eq_condExp_of_continuous hX hcont hG0 (hC t) (fun _ u _ => hX_eq u)
  have hXs : (fun ω => X (C s ω) ω) =ᵐ[P] P[G0 | G s] :=
    stoppedValue_ae_eq_condExp_of_continuous hX hcont hG0 (hC s) (fun _ u _ => hX_eq u)
  exact (condExp_congr_ae hXt).trans
    ((condExp_condExp_of_le (G.mono hst) (G.le t)).trans hXs.symm)

lemma liftTime_cut (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    liftTime (cut R t) ω = min (t : WithTop ℝ≥0) (R ω) := by
  unfold liftTime cut
  cases hR : R ω with
  | top =>
    rw [min_top_right]
    rfl
  | coe r =>
    rw [← WithTop.coe_min]
    rfl

lemma isStoppingTime_cut {G : Filtration ℝ≥0 m} {R : Ω → WithTop ℝ≥0}
    (hR : IsStoppingTime G R) (t : ℝ≥0) :
    IsStoppingTime G (liftTime (cut R t)) := by
  have hfun : liftTime (cut R t) = fun ω => min (t : WithTop ℝ≥0) (R ω) := by
    ext ω
    exact liftTime_cut R t ω
  rw [hfun]
  exact (isStoppingTime_const G t).min hR

lemma measurableSet_inter_lt_of_stoppingTime {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (liftTime τ)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) (u : ℝ≥0) :
    MeasurableSet[F u] (A ∩ {ω | τ ω < u}) := by
  by_cases hu : u = 0
  · subst hu
    have hempty : {ω | τ ω < (0 : ℝ≥0)} = ∅ := by
      ext ω
      simp
    rw [hempty, Set.inter_empty]
    exact @MeasurableSet.empty _ (F 0)
  · have hpos : (0 : ℝ≥0) < u := pos_iff_ne_zero.mpr hu
    have hset : A ∩ {ω | τ ω < u} =
        ⋃ k : ℕ, (A ∩ {ω | liftTime τ ω ≤ ((u * (k : ℝ≥0) / ((k : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, liftTime, WithTop.coe_le_coe]
      constructor
      · rintro ⟨hωA, hlt⟩
        have htend : Tendsto (fun k : ℕ => u * (k : ℝ≥0) / ((k : ℝ≥0) + 1)) atTop (𝓝 u) := by
          have h1 : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hsub : (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) =
                fun k : ℕ => 1 - 1 / ((k : ℝ) + 1) := by
              ext k
              have hk : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hk]
              ring
            rw [hsub]
            simpa using tendsto_const_nhds.sub h0
          have h2 : Tendsto (fun k : ℕ => (u : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (u : ℝ)) := by
            simpa using tendsto_const_nhds.mul h1
          rw [← NNReal.tendsto_coe]
          refine h2.congr fun k => ?_
          push_cast
          ring
        have hev : ∀ᶠ (k : ℕ) in atTop, τ ω < u * (k : ℝ≥0) / ((k : ℝ≥0) + 1) :=
          htend.eventually (Ioi_mem_nhds hlt)
        obtain ⟨k, hk⟩ := hev.exists
        exact ⟨k, hωA, hk.le⟩
      · rintro ⟨k, hωA, hle⟩
        refine ⟨hωA, hle.trans_lt ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        have hk : (k : ℝ≥0) < (k : ℝ≥0) + 1 := lt_add_one _
        exact mul_lt_mul_of_pos_left hk hpos
    rw [hset]
    refine MeasurableSet.iUnion fun k => ?_
    have hle_u : u * (k : ℝ≥0) / ((k : ℝ≥0) + 1) ≤ u := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_right le_rfl) bot_le
    exact F.mono hle_u _ (hA.2 _)

lemma isStoppingTime_clock_comp {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    {C : ℝ≥0 → Ω → ℝ≥0} (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω)) (hRC : RightContinuousClock C)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (clockFiltration F C hC hmono) (liftTime T)) :
    IsStoppingTime F (liftTime (fun ω => C (T ω) ω)) := by
  let G := clockFiltration F C hC hmono
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun u => ?_
  let Tk : ℕ → Ω → ℝ≥0 := fun k ω => dyadicCeil k (T ω)
  have hTk : ∀ k, IsStoppingTime G (liftTime (Tk k)) := fun k => isStoppingTime_dyadicCeil hT k
  have hset : {ω | liftTime (fun ω => C (T ω) ω) ω < (u : WithTop ℝ≥0)} =
      ⋃ k : ℕ, {ω | C (Tk k ω) ω < u} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, liftTime, WithTop.coe_lt_coe]
    constructor
    · intro hlt
      have htend_T : Tendsto (fun k => Tk k ω) atTop (𝓝[Ici (T ω)] (T ω)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicCeil (T ω))
          (Eventually.of_forall fun k => le_dyadicCeil k (T ω))
      have htend_C : Tendsto (fun k => C (Tk k ω) ω) atTop (𝓝 (C (T ω) ω)) :=
        (hRC ω (T ω)).tendsto.comp htend_T
      exact (htend_C.eventually (Iio_mem_nhds hlt)).exists
    · rintro ⟨k, hk⟩
      exact (hmono ω (le_dyadicCeil k (T ω))).trans_lt hk
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  have hset_k : {ω | C (Tk k ω) ω < u} =
      ⋃ v ∈ Set.range (Tk k), ({ω | liftTime (Tk k) ω = (v : WithTop ℝ≥0)} ∩ {ω | C v ω < u}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, liftTime, WithTop.coe_inj]
    constructor
    · intro hlt
      exact ⟨Tk k ω, ⟨ω, rfl⟩, rfl, hlt⟩
    · rintro ⟨v, _, rfl, hlt⟩
      exact hlt
  rw [hset_k]
  refine MeasurableSet.biUnion (countable_range_dyadicCeil T k) fun v _ => ?_
  have hAv : MeasurableSet[(hC v).measurableSpace] {ω | liftTime (Tk k) ω = (v : WithTop ℝ≥0)} :=
    (hTk k).measurableSet_eq v
  exact measurableSet_inter_lt_of_stoppingTime (hC v) hAv u

lemma continuous_stoppedProcess {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (S : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t => stoppedProcess X S t ω) := by
  cases hS : S ω with
  | top =>
    have heq : (fun t => stoppedProcess X S t ω) = fun t => X t ω := by
      ext t
      simp only [stoppedProcess, hS, min_top_right]
      rfl
    rw [heq]
    exact hcont ω
  | coe s =>
    have heq : (fun t => stoppedProcess X S t ω) = fun t => X (min t s) ω := by
      ext t
      simp only [stoppedProcess, hS, ← WithTop.coe_min]
      rfl
    rw [heq]
    exact (hcont ω).comp (continuous_id.min continuous_const)

lemma part1 {P : Measure Ω} [IsFiniteMeasure P] (F : Filtration ℝ≥0 m)
    (hF : F.IsRightContinuous)
    (X : ℝ≥0 → Ω → ℝ) (_hX : StronglyAdapted F X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω)) (hRC : RightContinuousClock C)
    (S R : ℕ → Ω → WithTop ℝ≥0)
    (_hS : IsLocalizingSequence F S P)
    (hSX : ∀ n, Martingale (stoppedProcess X (S n)) F P)
    (hR : IsLocalizingSequence (clockFiltration F C hC hmono) R P)
    (hbdd : ∀ n t, ∃ b, ∀ ω, C (cut (R n) t ω) ω ≤ b)
    (hle : ∀ n t, ∀ᵐ ω ∂P, ⊥ < R n ω → liftTime (fun x => C (cut (R n) t x) x) ω ≤ S n ω) :
    Locally (fun Y => Martingale Y (clockFiltration F C hC hmono) P)
      (clockFiltration F C hC hmono) (fun t ω => X (C t ω) ω) P := by
  haveI : F.IsRightContinuous := hF
  let G := clockFiltration F C hC hmono
  refine ⟨R, hR, fun n => ?_⟩
  let D : ℝ≥0 → Ω → ℝ≥0 := fun t ω => C (cut (R n) t ω) ω
  have hD_st : ∀ t, IsStoppingTime F (liftTime (D t)) := fun t =>
    isStoppingTime_clock_comp hC hmono hRC (isStoppingTime_cut (hR.isStoppingTime n) t)
  have hD_mono : ∀ ω, Monotone (fun t => D t ω) := fun ω s t hst => by
    apply hmono ω
    have h1 : liftTime (cut (R n) s) ω ≤ liftTime (cut (R n) t) ω := by
      rw [liftTime_cut, liftTime_cut]
      exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
    exact WithTop.coe_le_coe.1 h1
  have hD_le_C : ∀ t ω, liftTime (D t) ω ≤ liftTime (C t) ω := fun t ω => by
    apply WithTop.coe_le_coe.2
    apply hmono ω
    have h1 : liftTime (cut (R n) t) ω ≤ (t : WithTop ℝ≥0) := by
      rw [liftTime_cut]
      exact min_le_left _ _
    exact WithTop.coe_le_coe.1 h1
  let Y : ℝ≥0 → Ω → ℝ := stoppedProcess X (S n)
  have hY_cont : ∀ ω, Continuous (fun t => Y t ω) := fun ω =>
    continuous_stoppedProcess hcont (S n) ω
  have hZ_mart : Martingale (fun t ω => Y (D t ω) ω) (clockFiltration F D hD_st hD_mono) P :=
    part2 F Y (hSX n) hY_cont D hD_st hD_mono (hbdd n)
  let B : Set Ω := {ω | ⊥ < R n ω}
  have hB0 : MeasurableSet[G 0] B := by
    have hle0 : MeasurableSet[G 0] {ω | R n ω ≤ (0 : WithTop ℝ≥0)} :=
      (hR.isStoppingTime n) 0
    have hcompl : B = {ω | R n ω ≤ (0 : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp [B, pos_iff_ne_zero]
    rw [hcompl]
    exact hle0.compl
  let W : ℝ≥0 → Ω → ℝ :=
    stoppedProcess (fun i => B.indicator (fun ω => X (C i ω) ω)) (R n)
  have hW_eq : ∀ t ω, W t ω = B.indicator (fun ω => X (D t ω) ω) ω := fun t ω => rfl
  have hW_ae : ∀ t, W t =ᵐ[P] B.indicator (fun ω => Y (D t ω) ω) := fun t => by
    filter_upwards [hle n t] with ω hω
    rw [hW_eq]
    by_cases hBω : ω ∈ B
    · rw [Set.indicator_of_mem hBω, Set.indicator_of_mem hBω]
      have hmin : min ((D t ω : ℝ≥0) : WithTop ℝ≥0) (S n ω) = (D t ω : WithTop ℝ≥0) :=
        min_eq_left (hω hBω)
      change X (D t ω) ω = X (min ((D t ω : ℝ≥0) : WithTop ℝ≥0) (S n ω)).untopA ω
      rw [hmin]
      rfl
    · simp [Set.indicator_of_notMem hBω]
  have hW_adapt : StronglyAdapted G W := by
    intro t
    have hX_D : StronglyMeasurable[(hD_st t).measurableSpace] (fun ω => X (D t ω) ω) :=
      stronglyMeasurable_comp_stoppingTime _hX hcont (hD_st t)
    have hX_Gt : StronglyMeasurable[G t] (fun ω => X (D t ω) ω) :=
      hX_D.mono ((hD_st t).measurableSpace_mono (hC t) (hD_le_C t))
    have hBt : MeasurableSet[G t] B := G.mono bot_le _ hB0
    have hfun : W t = B.indicator (fun ω => X (D t ω) ω) := funext (hW_eq t)
    rw [hfun]
    exact hX_Gt.indicator hBt
  refine ⟨hW_adapt, ?_⟩
  intro s t hst
  have hWt_int : Integrable (W t) P :=
    ((hZ_mart.integrable t).indicator (G.le 0 _ hB0)).congr (hW_ae t).symm
  have hWs_int : Integrable (W s) P :=
    ((hZ_mart.integrable s).indicator (G.le 0 _ hB0)).congr (hW_ae s).symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq (G.le s) hWt_int
    (fun A _ _ => hWs_int.integrableOn) ?_ (hW_adapt s).aestronglyMeasurable).symm
  intro A hA _
  have hA_m : MeasurableSet[m] A := G.le s _ hA
  have hB_s : MeasurableSet[G s] B := G.mono bot_le _ hB0
  have hB_m : MeasurableSet[m] B := G.le 0 _ hB0
  rw [setIntegral_congr_ae hA_m ((hW_ae s).mono fun ω hω _ => hω),
    setIntegral_congr_ae hA_m ((hW_ae t).mono fun ω hω _ => hω),
    setIntegral_indicator hB_m, setIntegral_indicator hB_m]
  let A1 : Set Ω := (A ∩ B) ∩ {ω | R n ω ≤ (s : WithTop ℝ≥0)}
  let A2 : Set Ω := (A ∩ B) ∩ {ω | (s : WithTop ℝ≥0) < R n ω}
  have hle_s : MeasurableSet[G s] {ω | R n ω ≤ (s : WithTop ℝ≥0)} := (hR.isStoppingTime n) s
  have hgt_s : MeasurableSet[G s] {ω | (s : WithTop ℝ≥0) < R n ω} := by
    have : {ω | (s : WithTop ℝ≥0) < R n ω} = {ω | R n ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
      exact not_le.symm
    rw [this]
    exact hle_s.compl
  have hA1_m : MeasurableSet[m] A1 := G.le s _ ((hA.inter hB_s).inter hle_s)
  have hA2_Gs : MeasurableSet[G s] A2 := (hA.inter hB_s).inter hgt_s
  have hA2_m : MeasurableSet[m] A2 := G.le s _ hA2_Gs
  have hdisj : Disjoint A1 A2 := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact not_lt_of_ge (by simpa using h1) (by simpa using h2)
  have hunion : A ∩ B = A1 ∪ A2 := by
    ext ω
    simp only [A1, A2, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    have := le_or_gt (R n ω) (s : WithTop ℝ≥0)
    tauto
  rw [hunion,
    setIntegral_union hdisj hA2_m (hZ_mart.integrable s).integrableOn
      (hZ_mart.integrable s).integrableOn,
    setIntegral_union hdisj hA2_m (hZ_mart.integrable t).integrableOn
      (hZ_mart.integrable t).integrableOn]
  have hI1 : ∫ ω in A1, Y (D s ω) ω ∂P = ∫ ω in A1, Y (D t ω) ω ∂P := by
    refine setIntegral_congr_fun hA1_m fun ω hω => ?_
    have hRs : R n ω ≤ (s : WithTop ℝ≥0) := hω.2
    have hRt : R n ω ≤ (t : WithTop ℝ≥0) := hRs.trans (WithTop.coe_le_coe.2 hst)
    have hcut : cut (R n) s ω = cut (R n) t ω := by
      unfold cut
      rw [min_eq_right hRs, min_eq_right hRt]
    simp [D, hcut]
  have hA2_Ds : MeasurableSet[(hD_st s).measurableSpace] A2 := by
    refine ⟨hA2_Gs.1, fun u => ?_⟩
    have hEq : A2 ∩ {ω | liftTime (D s) ω ≤ (u : WithTop ℝ≥0)} =
        A2 ∩ {ω | liftTime (C s) ω ≤ (u : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_congr_right_iff]
      intro hω
      have hcut : cut (R n) s ω = s := by
        unfold cut
        rw [min_eq_left hω.2.le]
        rfl
      simp [D, liftTime, hcut]
    rw [hEq]
    exact hA2_Gs.2 u
  have hI2 : ∫ ω in A2, Y (D s ω) ω ∂P = ∫ ω in A2, Y (D t ω) ω ∂P :=
    hZ_mart.setIntegral_eq hst hA2_Ds
  rw [hI1, hI2]

lemma part4 {P : Measure Ω} [IsFiniteMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X F P) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (b : ℝ≥0) :
    ∃ (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
      (hmono : ∀ ω, Monotone (fun t => C t ω)),
      (∀ t ω, C t ω = if t < 1 then 0 else b) ∧
      RightContinuousClock C ∧
      Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P ∧
      ∀ ω, (¬ ContinuousAt (fun t => X (C t ω) ω) 1) ↔ X b ω ≠ X 0 ω := by
  let C : ℝ≥0 → Ω → ℝ≥0 := fun t _ => if t < 1 then 0 else b
  have hC : ∀ t, IsStoppingTime F (liftTime (C t)) := fun t =>
    isStoppingTime_const F (if t < 1 then 0 else b)
  have hmono : ∀ ω, Monotone (fun t => C t ω) := by
    intro ω s t hst
    dsimp [C]
    split_ifs with hs ht ht
    · exact le_rfl
    · exact bot_le
    · exact absurd (hst.trans_lt ht) hs
    · exact le_rfl
  have hRC : RightContinuousClock C := by
    intro ω t
    by_cases ht : t < 1
    · have hmem : Iio (1 : ℝ≥0) ∈ 𝓝[Ici t] t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hev : (fun u => C u ω) =ᶠ[𝓝[Ici t] t] fun _ => (0 : ℝ≥0) := by
        filter_upwards [hmem] with u hu
        simp [C, Set.mem_Iio.mp hu]
      exact (continuousWithinAt_const (b := (0 : ℝ≥0))).congr_of_eventuallyEq hev (by simp [C, ht])
    · have hev : (fun u => C u ω) =ᶠ[𝓝[Ici t] t] fun _ => b := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have h1 : ¬ u < 1 := fun hlt => ht (lt_of_le_of_lt hu hlt)
        simp [C, h1]
      exact (continuousWithinAt_const (b := b)).congr_of_eventuallyEq hev (by simp [C, ht])
  have hmart : Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P := by
    refine part2 F X hX hcont C hC hmono fun t => ⟨b, fun ω => ?_⟩
    dsimp [C]
    split_ifs
    · exact bot_le
    · exact le_rfl
  refine ⟨C, hC, hmono, fun _ _ => rfl, hRC, hmart, fun ω => ?_⟩
  constructor
  · intro hnc heq
    apply hnc
    have hconst : (fun t => X (C t ω) ω) = fun _ => X 0 ω := by
      ext t
      dsimp [C]
      split_ifs
      · rfl
      · exact heq
    rw [hconst]
    exact continuousAt_const
  · intro hne hc
    apply hne
    have htend_seq : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 (1 : ℝ≥0)) := by
      rw [← NNReal.tendsto_coe]
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub : (fun n : ℕ => (((n : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)) =
          fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
        ext n
        push_cast
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]
        ring
      rw [hsub]
      simpa using tendsto_const_nhds.sub h0
    have h1 : Tendsto (fun n : ℕ => X (C ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) ω) ω) atTop
        (𝓝 (X (C 1 ω) ω)) :=
      hc.tendsto.comp htend_seq
    have hval : ∀ n : ℕ, X (C ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) ω) ω = X 0 ω := fun n => by
      have hlt : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        exact lt_add_one _
      simp [C, hlt]
    simp_rw [hval] at h1
    have hC1 : X (C 1 ω) ω = X b ω := by simp [C]
    rw [hC1] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

end OMA.P_mo_308084

theorem OMA.solution : type_of% @OMA.S_mo_308084.main := by
  intro Ω m P _ F
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_308084.part1 F
  · exact OMA.P_mo_308084.part2 F
  · exact OMA.P_mo_308084.part3 F
  · exact OMA.P_mo_308084.part4 F
