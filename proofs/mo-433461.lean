import OMAStatements.S_mo_433461

open MeasureTheory Set OMA.S_mo_433461
open scoped NNReal

namespace OMA.P_mo_433461

local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩

private lemma trajectory_zero (x : ℝ) (ω : Path) : trajectory x ω 0 = x := by
  simp [trajectory]

private lemma exitBy_le {t T r : ℝ≥0} {x : ℝ} {ω : Path}
    (ht : 0 < t) (hr : r ≤ T - t) (hx : trajectory x ω r ∉ Ioo (0 : ℝ) 1) :
    exitBy t T x ω ≤ r := by
  unfold exitBy
  exact hittingBtwn_le_of_mem (by exact zero_le) hr ⟨lt_of_lt_of_le ht (le_self_add), hx⟩

private lemma payoff_at_one {t T : ℝ≥0} (ht : 0 < t) (htT : t < T)
    (f g : ℝ → ℝ) (ω : Path) :
    payoff t T 1 f g ω = (Ioo (0 : ℝ) (T : ℝ)).indicator g (↑(T - t) : ℝ) := by
  have hexit : exitBy t T 1 ω = 0 :=
    le_antisymm (exitBy_le ht (by exact zero_le) (by simp [trajectory_zero])) (by exact zero_le)
  have hd : 0 < T - t := tsub_pos_of_lt htT
  simp [payoff, hexit, hd.not_ge, trajectory_zero]

private lemma control_zero {μ : Measure Path} [IsProbabilityMeasure μ]
    {T : ℝ≥0} {f g : ℝ → ℝ}
    (hcancel : ∀ t : ℝ≥0, t < T → ∀ x : ℝ, (∫ ω, payoff t T x f g ω ∂μ) = 0) :
    ∀ s : ℝ, (Ioo (0 : ℝ) (T : ℝ)).indicator g s = 0 := by
  intro s
  by_cases hs : s ∈ Ioo (0 : ℝ) (T : ℝ)
  · let d := s.toNNReal
    have hd : (d : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hdpos : 0 < d := by exact_mod_cast (show (0 : ℝ) < (d : ℝ) from hd ▸ hs.1)
    have hdT : d < T := by exact_mod_cast (show (d : ℝ) < (T : ℝ) from hd ▸ hs.2)
    have ht : 0 < T - d := tsub_pos_of_lt hdT
    have htT : T - d < T := tsub_lt_self (lt_trans hdpos hdT) hdpos
    have h := hcancel (T - d) htT 1
    simp_rw [payoff_at_one ht htT f g] at h
    simpa [tsub_tsub_cancel_of_le hdT.le, hd] using h
  · simp [indicator_of_notMem hs]

private def stays (d : ℝ≥0) : Set Path :=
  {ω | MapsTo (trajectory (1 / 2) ω) (Icc 0 d) (Ioo (0 : ℝ) 1)}

private lemma stays_measurable (d : ℝ≥0) : MeasurableSet (stays d) := by
  have hc : Continuous (trajectory (1 / 2)) := by
    unfold trajectory
    exact (ContinuousMap.continuous_const'.comp
      (continuous_const.sub (continuous_eval_const 0))).add continuous_id
  exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioo).preimage hc).measurableSet

private lemma exists_stays_pos (μ : Measure Path) [IsProbabilityMeasure μ]
    {T : ℝ≥0} (hT : 0 < T) :
    ∃ d : ℝ≥0, 0 < d ∧ d < T ∧ 0 < μ (stays d) := by
  let duration (n : ℕ) : ℝ≥0 := T / ((n : ℝ≥0) + 2)
  have hdpos (n : ℕ) : 0 < duration n := by unfold duration; positivity
  have hdT (n : ℕ) : duration n < T := by
    apply div_lt_self hT
    calc
      (1 : ℝ≥0) < 2 := by norm_num
      _ ≤ (n : ℝ≥0) + 2 := le_add_of_nonneg_left zero_le
  have hcover : (⋃ n : ℕ, stays (duration n)) = univ := by
    apply eq_univ_of_forall
    intro ω
    have hstart : trajectory (1 / 2) ω 0 ∈ Ioo (0 : ℝ) 1 := by
      rw [trajectory_zero]
      norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_Ioo.preimage (trajectory (1 / 2) ω).continuous).mem_nhds hstart)
    obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / ε)
    have hsmall : ((duration n : ℝ≥0) : ℝ) < ε := by
      change ((T / ((n : ℝ≥0) + 2) : ℝ≥0) : ℝ) < ε
      push_cast
      have hden : (0 : ℝ) < n + 2 := by positivity
      apply (div_lt_iff₀ hden).2
      have hn' := (div_lt_iff₀ hε).1 hn
      nlinarith
    refine mem_iUnion.mpr ⟨n, ?_⟩
    intro s hs
    apply hball
    have hdist : dist s (0 : ℝ≥0) = (s : ℝ) := by
      change dist (s : ℝ) ((0 : ℝ≥0) : ℝ) = (s : ℝ)
      simp [abs_of_nonneg s.coe_nonneg]
    exact Metric.mem_ball.mpr (hdist ▸ hsmall.trans_le' (by exact_mod_cast hs.2))
  have hex : ∃ n : ℕ, 0 < μ (stays (duration n)) := by
    by_contra! hn
    have hz : μ (⋃ n : ℕ, stays (duration n)) = 0 :=
      measure_iUnion_null_iff.mpr (fun n ↦ nonpos_iff_eq_zero.mp (hn n))
    simp [hcover] at hz
  obtain ⟨n, hn⟩ := hex
  exact ⟨duration n, hdpos n, hdT n, hn⟩

private lemma payoff_one_eq_indicator {t T : ℝ≥0} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : ∀ s : ℝ, (Ioo (0 : ℝ) (T : ℝ)).indicator g s = 0) (ω : Path) :
    payoff t T (1 / 2) (fun _ ↦ 1) g ω = (stays (T - t)).indicator 1 ω := by
  classical
  have hs : ω ∈ stays (T - t) ↔
      T - t ≤ exitBy t T (1 / 2) ω ∧ trajectory (1 / 2) ω (T - t) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · intro hw
      refine ⟨?_, hw ⟨zero_le, le_rfl⟩⟩
      have heq : exitBy t T (1 / 2) ω = T - t := by
        unfold exitBy
        apply hittingBtwn_eq_end_iff.mpr
        rintro ⟨s, hs, _, hout⟩
        exact (hout (hw hs)).elim
      exact heq.ge
    · rintro ⟨he, hend⟩ s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · by_contra hout
        exact (not_le_of_gt hlt) (he.trans (exitBy_le ht hs.2 hout))
      · exact hend
  simp only [payoff, hg, ite_self, add_zero]
  by_cases he : T - t ≤ exitBy t T (1 / 2) ω <;>
    by_cases hend : trajectory (1 / 2) ω (T - t) ∈ Ioo (0 : ℝ) 1 <;>
    simp only [Set.indicator, hs, he, hend, if_true, if_false, true_and, false_and, Pi.one_apply]

lemma no_control_for_one (μ : Measure Path) [IsProbabilityMeasure μ]
    {T : ℝ≥0} (hT : 0 < T) : ¬ CanCancel μ T (fun _ ↦ 1) := by
  rintro ⟨g, _, hg⟩
  have hzero := control_zero (fun t ht x ↦ (hg t ht x).2)
  obtain ⟨d, hd, hdT, hpositive⟩ := exists_stays_pos μ hT
  have ht : 0 < T - d := tsub_pos_of_lt hdT
  have htT : T - d < T := tsub_lt_self hT hd
  have h := (hg (T - d) htT (1 / 2)).2
  simp_rw [payoff_one_eq_indicator ht hzero, tsub_tsub_cancel_of_le hdT.le] at h
  rw [integral_indicator_one (stays_measurable d)] at h
  exact (ENNReal.toReal_pos hpositive.ne' (measure_ne_top μ _)).ne' h

end OMA.P_mo_433461

theorem OMA.solution : type_of% @OMA.S_mo_433461.main := by
  intro μ hμ _ T hT h
  let _ : IsProbabilityMeasure μ := hμ
  exact OMA.P_mo_433461.no_control_for_one μ hT (h _ (memLp_const 1))
