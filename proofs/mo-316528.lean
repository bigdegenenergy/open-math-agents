import OMAStatements.S_mo_316528

open OMA.S_mo_316528

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_316528

instance sfin_ballLaw {n : ℕ} {R : ℝ} : SFinite (ballLaw n R) := by
  unfold ballLaw; infer_instance

lemma fb {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℝ)
    (S : Set (Ω × Space n)) (hS : MeasurableSet S) (b : ℝ≥0∞)
    (h' : μ.prod (ballLaw n R) S ≤ b) : FractionBound μ R S b := by
  have h : ∫⁻ ω, ballLaw n R {x | (ω, x) ∈ S} ∂μ ≤ b := by
    have e : ∫⁻ ω, ballLaw n R {x | (ω, x) ∈ S} ∂μ = μ.prod (ballLaw n R) S :=
      (Measure.prod_apply hS).symm
    rw [e]; exact h'
  refine ⟨h, fun η hη => ?_⟩
  have hm : Measurable fun ω => ballLaw n R (Prod.mk ω ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  calc μ {ω | ENNReal.ofReal η ≤ ballLaw n R {x | (ω, x) ∈ S}}
      ≤ (∫⁻ ω, ballLaw n R {x | (ω, x) ∈ S} ∂μ) / ENNReal.ofReal η :=
        meas_ge_le_lintegral_div hm.aemeasurable (by simpa using hη) ENNReal.ofReal_ne_top
    _ ≤ b / ENNReal.ofReal η := by gcongr

lemma ind_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (f : Ω → ℝ≥0∞) (h : ∀ ω ∈ A, 1 ≤ f ω) : μ A ≤ ∫⁻ ω, f ω ∂μ := by
  rw [← lintegral_indicator_one hA]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]; exact h ω hω
  · rw [Set.indicator_of_notMem hω]; exact bot_le

lemma one_le_pc {n : ℕ} (L : Submodule ℤ (Space n)) (c : Space n) (r : ℝ) (z : Space n)
    (hz : z ∈ L) (h0 : z ≠ 0) (hd : dist z c ≤ r) : 1 ≤ pointCount L c r := by
  unfold pointCount
  calc (1 : ℝ≥0∞) = Measure.count ({⟨z, hz⟩} : Set L) := (Measure.count_singleton _).symm
    _ ≤ _ := measure_mono (by
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨h0, hd⟩)

lemma volball {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : Space n) r) =
      ENNReal.ofReal r ^ n * volume (Metric.ball (0 : Space n) 1) := by
  have : Nontrivial (Space n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.addHaar_ball volume 0 hr.le, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le]

lemma ballLaw_univ {n : ℕ} {R : ℝ} (hR : 0 < R) : ballLaw n R Set.univ = 1 := by
  rw [ballLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne

lemma ballLaw_le {n : ℕ} (R : ℝ) (A : Set (Space n)) :
    ballLaw n R A ≤ (volume (Metric.ball (0 : Space n) R))⁻¹ * volume A := by
  rw [ballLaw, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)

lemma lint_le {n : ℕ} {R : ℝ} (hR : 0 < R) (f : Space n → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ x ∈ Metric.ball (0 : Space n) R, f x ≤ c) : ∫⁻ x, f x ∂(ballLaw n R) ≤ c := by
  have hae : ∀ᵐ x ∂(ballLaw n R), x ∈ Metric.ball (0 : Space n) R :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _
  calc ∫⁻ x, f x ∂ballLaw n R ≤ ∫⁻ _, c ∂ballLaw n R :=
        lintegral_mono_ae (hae.mono fun x hx => h x hx)
    _ = c := by rw [lintegral_const, ballLaw_univ hR, mul_one]

lemma vol_le {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (q : Rounding n Ω) (ω : Ω) :
    volume {x | q.point ω x = 0} ≤ addCovolume (q.lattice ω) (Space n) volume := by
  have := q.discrete ω
  have := q.fullRank ω
  have hF := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ (q.lattice ω)) volume
  have : MeasurableVAdd (q.lattice ω) (Space n) :=
    (inferInstance : MeasurableVAdd (q.lattice ω).toAddSubgroup (Space n))
  have : VAddInvariantMeasure (q.lattice ω) (Space n) volume :=
    (inferInstance : VAddInvariantMeasure (q.lattice ω).toAddSubgroup (Space n) volume)
  rw [hF.covolume_eq_volume volume]
  have hp : Measurable fun x => q.point ω x :=
    q.measurable.comp (measurable_const.prodMk measurable_id)
  refine hF.measure_le_of_pairwise_disjoint
    (measurableSet_eq_fun hp measurable_const).nullMeasurableSet ?_
  intro g₁ g₂ hne
  refine Disjoint.aedisjoint ?_
  dsimp [Function.onFun]
  refine (Disjoint.inf_left _ ?_).inf_right _
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  simp only [Set.mem_setOf_eq] at hx hy
  change (g₂ : Space n) + y = (g₁ : Space n) + x at hxy
  have h1 := q.translate ω g₂ y
  have h2 := q.translate ω g₁ x
  have := congrArg (q.point ω) hxy
  rw [h1, h2, hy, hx, add_zero, add_zero] at this
  exact hne (Subtype.ext this.symm)

lemma radial_meas {n : ℕ} : Measurable (radial (n := n)) := by
  unfold radial
  fun_prop

lemma part2 {n : ℕ} (hn : 2 ≤ n) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Rounding n Ω) (hB : BallMean μ q.lattice)
    (R ε : ℝ) (hR : 1 < R) (hε : 0 < ε) (g : Space n → Space n) (hg : Measurable g) :
    FractionBound μ R {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
      (((ENNReal.ofReal R)^n)⁻¹ + (ENNReal.ofReal ε)^n) := by
  have hR0 : 0 < R := by linarith
  have hp : Measurable fun z : Ω × Space n => q.point z.1 z.2 := q.measurable
  have hS : MeasurableSet {z : Ω × Space n | dist (g z.2) (q.remainder z.1 z.2) < ε} :=
    measurableSet_lt ((hg.comp measurable_snd).dist (measurable_snd.sub hp)) measurable_const
  refine fb μ R _ hS _ ?_
  set A : Set (Ω × Space n) := {z | q.point z.1 z.2 = 0} with hAdef
  set B : Set (Ω × Space n) :=
    {z | dist (g z.2) (z.2 - q.point z.1 z.2) < ε ∧ q.point z.1 z.2 ≠ 0} with hBdef
  have hAm : MeasurableSet A := measurableSet_eq_fun hp measurable_const
  have hBm : MeasurableSet B :=
    (measurableSet_lt ((hg.comp measurable_snd).dist (measurable_snd.sub hp)) measurable_const).inter
      (measurableSet_eq_fun hp measurable_const).compl
  have hsub : {z : Ω × Space n | dist (g z.2) (q.remainder z.1 z.2) < ε} ⊆ A ∪ B := by
    intro z hz
    by_cases h : q.point z.1 z.2 = 0
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hV1 : volume (Metric.ball (0 : Space n) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  have hV1t : volume (Metric.ball (0 : Space n) 1) ≠ ∞ := measure_ball_lt_top.ne
  calc μ.prod (ballLaw n R) {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
      ≤ μ.prod (ballLaw n R) (A ∪ B) := measure_mono hsub
    _ ≤ μ.prod (ballLaw n R) A + μ.prod (ballLaw n R) B := measure_union_le _ _
    _ ≤ _ := by
      gcongr
      · rw [Measure.prod_apply hAm]
        calc ∫⁻ ω, ballLaw n R (Prod.mk ω ⁻¹' A) ∂μ ≤ ∫⁻ _, ((ENNReal.ofReal R)^n)⁻¹ ∂μ := by
              refine lintegral_mono fun ω => ?_
              calc ballLaw n R (Prod.mk ω ⁻¹' A)
                  ≤ (volume (Metric.ball (0 : Space n) R))⁻¹ * volume (Prod.mk ω ⁻¹' A) :=
                    ballLaw_le R _
                _ ≤ (volume (Metric.ball (0 : Space n) R))⁻¹ *
                      volume (Metric.ball (0 : Space n) 1) := by
                    refine mul_le_mul' le_rfl ?_
                    rw [← q.covolume ω]
                    exact vol_le q ω
                _ = ((ENNReal.ofReal R)^n)⁻¹ := by
                    rw [volball hn hR0, ENNReal.mul_inv (Or.inr hV1t) (Or.inr hV1), mul_assoc,
                      ENNReal.inv_mul_cancel hV1 hV1t, mul_one]
          _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      · rw [Measure.prod_apply_symm hBm]
        refine lint_le hR0 _ _ fun x _ => ?_
        calc μ ((fun ω => (ω, x)) ⁻¹' B)
            ≤ ∫⁻ ω, pointCount (q.lattice ω) (x - g x) ε ∂μ := by
              refine ind_le μ _ (hBm.preimage measurable_prodMk_right) _ fun ω hω => ?_
              obtain ⟨h1, h2⟩ := hω
              refine one_le_pc _ _ _ _ (q.member ω x) h2 (le_of_lt ?_)
              have : dist (q.point ω x) (x - g x) = dist (g x) (x - q.point ω x) := by
                rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
              rw [this]; exact h1
          _ = _ := hB _ _ hε

lemma part1 {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Rounding n Ω) (hB : BallMean μ q.lattice)
    (R : ℝ) (hR0 : 0 < R) (hR : R < 1) :
    FractionBound μ R {z | radial z.2 ≠ q.remainder z.1 z.2} ((ENNReal.ofReal R)^n) := by
  have hp : Measurable fun z : Ω × Space n => q.point z.1 z.2 := q.measurable
  have hS : MeasurableSet {z : Ω × Space n | radial z.2 ≠ q.remainder z.1 z.2} :=
    (measurableSet_eq_fun (radial_meas.comp measurable_snd) (measurable_snd.sub hp)).compl
  refine fb μ R _ hS _ ?_
  rw [Measure.prod_apply_symm hS]
  refine lint_le hR0 _ _ fun x hx => ?_
  rw [mem_ball_zero_iff] at hx
  have hrad : radial x = x := by
    by_cases hx0 : x = 0
    · subst hx0; simp [radial]
    · have hfl : ⌊‖x‖ / 2⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        constructor
        · positivity
        · linarith [norm_nonneg x]
      have hn0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
      simp only [radial, hfl, Int.cast_zero, mul_zero, sub_zero, div_self hn0, one_smul]
  calc μ ((fun ω => (ω, x)) ⁻¹' {z | radial z.2 ≠ q.remainder z.1 z.2})
      ≤ ∫⁻ ω, pointCount (q.lattice ω) x R ∂μ := by
        refine ind_le μ _ (hS.preimage measurable_prodMk_right) _ fun ω hω => ?_
        have hω' : radial x ≠ x - q.point ω x := hω
        rw [hrad] at hω'
        have h0 : q.point ω x ≠ 0 := by
          intro h; rw [h, sub_zero] at hω'; exact hω' rfl
        refine one_le_pc _ _ _ _ (q.member ω x) h0 ?_
        rw [dist_comm]
        calc dist x (q.point ω x) ≤ dist x 0 := q.nearest ω x 0 (zero_mem _)
          _ = ‖x‖ := dist_zero_right x
          _ ≤ R := hx.le
    _ = _ := hB _ _ hR0

end OMA.P_mo_316528

theorem OMA.solution : type_of% @OMA.S_mo_316528.main := by
  refine ⟨fun n hn Ω _ μ _ q hB => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun R hR0 hR => OMA.P_mo_316528.part1 μ q hB R hR0 hR
  · exact fun R ε hR hε _ g hg => OMA.P_mo_316528.part2 hn μ q hB R ε hR hε g hg
  · exact fun R ε hR hε _ =>
      OMA.P_mo_316528.part2 hn μ q hB R ε hR hε _ OMA.P_mo_316528.radial_meas
  · exact fun R hR0 hR => tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR
  · intro R ε hR hε hε1
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith : (0:ℝ) ≤ R))
      (inv_lt_one_of_one_lt₀ hR)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hε.le hε1
    simpa using h1.add h2
