import OMAStatements.S_mo_115772

open MeasureTheory Set
open scoped NNReal ENNReal

namespace OMA.P_mo_115772

open OMA.S_mo_115772

private noncomputable def limitTime {ι κ : Type} (U : ι → κ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ i, ⨅ j, U i j

private def hasWitnesses {ι κ : Type} (U : ι → κ → ℝ≥0∞) : Prop :=
  ∀ i, ∃ j, U i j < limitTime U

-- Require a strictly earlier witness at every lower level.
private noncomputable def witnessedTime {ι κ : Type} (U : ι → κ → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact if hasWitnesses U then limitTime U else ⊤

private noncomputable def restrictTimes {ι κ : Type} (U : ι → κ → ℝ≥0∞)
    (t : ℝ≥0) : ι → κ → ℝ≥0∞ :=
  fun i j => if U i j ≤ (t : ℝ≥0∞) then U i j else ⊤

private theorem limitTime_restrict {ι κ : Type} (U : ι → κ → ℝ≥0∞) (t : ℝ≥0)
    (h : ∀ i, ∃ j, U i j ≤ (t : ℝ≥0∞)) :
    limitTime (restrictTimes U t) = limitTime U := by
  unfold limitTime
  congr 1
  funext i
  obtain ⟨j, hj⟩ := h i
  refine le_antisymm (le_iInf fun k => ?_) (le_iInf fun k => ?_)
  · by_cases hk : U i k ≤ (t : ℝ≥0∞)
    · calc
        (⨅ l, restrictTimes U t i l) ≤ restrictTimes U t i k := iInf_le _ _
        _ = U i k := if_pos hk
    · have hbound : (⨅ l, restrictTimes U t i l) ≤ U i j := by
        calc
          (⨅ l, restrictTimes U t i l) ≤ restrictTimes U t i j := iInf_le _ _
          _ = U i j := if_pos hj
      exact hbound.trans (hj.trans (le_of_not_ge hk))
  · exact (iInf_le (U i) k).trans (by simp [restrictTimes]; split <;> simp)

private theorem witnessedTime_le_iff {ι κ : Type} (U : ι → κ → ℝ≥0∞) (t : ℝ≥0) :
    witnessedTime U ≤ (t : ℝ≥0∞) ↔
      witnessedTime (restrictTimes U t) ≤ (t : ℝ≥0∞) := by
  classical
  have hiff (V : ι → κ → ℝ≥0∞) :
      witnessedTime V ≤ (t : ℝ≥0∞) ↔ hasWitnesses V ∧ limitTime V ≤ (t : ℝ≥0∞) := by
    by_cases h : hasWitnesses V <;> simp [witnessedTime, h]
  rw [hiff, hiff]
  constructor
  · rintro ⟨hw, ht⟩
    have hex : ∀ i, ∃ j, U i j ≤ (t : ℝ≥0∞) := fun i => by
      obtain ⟨j, hj⟩ := hw i
      exact ⟨j, hj.le.trans ht⟩
    have he := limitTime_restrict U t hex
    refine ⟨fun i => ?_, he.le.trans ht⟩
    obtain ⟨j, hj⟩ := hw i
    exact ⟨j, by simpa [restrictTimes, hj.le.trans ht, he] using hj⟩
  · rintro ⟨hw, ht⟩
    have get (i : ι) : ∃ j, U i j ≤ (t : ℝ≥0∞) ∧
        U i j < limitTime (restrictTimes U t) := by
      obtain ⟨j, hj⟩ := hw i
      by_cases hk : U i j ≤ (t : ℝ≥0∞)
      · exact ⟨j, hk, by simpa [restrictTimes, hk] using hj⟩
      · simp [restrictTimes, hk] at hj
    have he := limitTime_restrict U t fun i => (get i).imp fun _ h => h.1
    refine ⟨fun i => ?_, he.ge.trans ht⟩
    obtain ⟨j, _, hj⟩ := get i
    exact ⟨j, he ▸ hj⟩

private theorem measurable_witnessedTime {ι κ Ω : Type} [Countable ι] [Countable κ]
    {m : MeasurableSpace Ω} {U : ι → κ → Ω → ℝ≥0∞}
    (hU : ∀ i j, Measurable[m] (U i j)) :
    Measurable[m] (fun ω => witnessedTime (fun i j => U i j ω)) := by
  classical
  have hl : Measurable[m] (fun ω => limitTime (fun i j => U i j ω)) :=
    Measurable.iSup fun i => Measurable.iInf (hU i)
  have hw : MeasurableSet[m] {ω : Ω | hasWitnesses (fun i j => U i j ω)} := by
    change MeasurableSet[m] {ω : Ω | ∀ i, ∃ j, U i j ω < limitTime (fun i j => U i j ω)}
    simpa only [Set.ofPred_forall, Set.ofPred_exists] using
      (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
        measurableSet_lt (hU i j) hl)
  exact hl.piecewise hw measurable_const

private noncomputable def ratTime (q : ℚ) : ℝ≥0 :=
  (q : ℝ).toNNReal

private theorem exists_ratTime_btwn {s t : ℝ≥0} (h : s < t) :
    ∃ q : ℚ, s < ratTime q ∧ ratTime q < t := by
  obtain ⟨q, hq, hs, ht⟩ := (NNReal.lt_iff_exists_rat_btwn s t).1 h
  exact ⟨q, hs, ht⟩

private abbrev Levels (a : ℝ) := {b : ℚ // (b : ℝ) < a}

private noncomputable def pathTime {a : ℝ} (x : ℝ≥0 → ℝ)
    (b : Levels a) (p : ℚ × ℚ) : ℝ≥0∞ := by
  classical
  exact if ratTime p.1 < ratTime p.2 ∧ (b.val : ℝ) < x (ratTime p.1) then
    (ratTime p.2 : ℝ≥0∞) else ⊤

private theorem firstHit_le {x : ℝ≥0 → ℝ} {a : ℝ} {t : ℝ≥0} (h : a ≤ x t) :
    firstHit x a ≤ (t : ℝ≥0∞) := by
  have he : ({s | a ≤ x s} : Set ℝ≥0).Nonempty := ⟨t, h⟩
  simpa only [firstHit, if_pos he, ENNReal.coe_le_coe] using
    (csInf_le (OrderBot.bddBelow _) h : sInf {s : ℝ≥0 | a ≤ x s} ≤ t)

private theorem limitTime_ge_firstHit {x : ℝ≥0 → ℝ} {a : ℝ} (hc : Continuous x) :
    firstHit x a ≤ limitTime (pathTime (a := a) x) := by
  by_contra! h
  obtain ⟨t', hlt, hth⟩ := exists_between h
  have hfin : t' ≠ ⊤ := (hth.trans_le le_top).ne
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hbelow (s : ℝ≥0) (hs : s ≤ t) : x s < a := by
    by_contra! hab
    exact (not_le_of_gt hth) ((firstHit_le hab).trans (ENNReal.coe_le_coe.2 hs))
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 zero_le) hc.continuousOn
  obtain ⟨b, hb, hba⟩ := exists_rat_btwn (hbelow s hs.2)
  let c : Levels a := ⟨b, hba⟩
  have hh : (t : ℝ≥0∞) ≤ ⨅ p, pathTime x c p := by
    refine le_iInf fun p => ?_
    unfold pathTime
    split
    · rename_i hp
      rw [ENNReal.coe_le_coe]
      by_contra! hpt
      have hmax : x (ratTime p.1) ≤ x s := hsmax ⟨zero_le, (hp.1.trans hpt).le⟩
      exact (not_lt_of_ge (hmax.trans hb.le)) hp.2
    · exact le_top
  exact (not_le_of_gt hlt) (hh.trans (le_iSup (fun i => ⨅ j, pathTime x i j) c))

private theorem before_hit_witness {x : ℝ≥0 → ℝ} {a : ℝ} (hc : Continuous x)
    {t : ℝ≥0} (ht : 0 < t) (hx : a ≤ x t) (b : Levels a) :
    ∃ p, pathTime x b p < (t : ℝ≥0∞) := by
  have hb : (b.val : ℝ) < x t := b.property.trans_le hx
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hc.continuousAt (x t - b.val)
    (sub_pos.2 hb)
  have hs : max 0 ((t : ℝ) - δ) < (t : ℝ) :=
    max_lt (by exact_mod_cast ht) (sub_lt_self _ hδ)
  obtain ⟨q, hq, hqt⟩ := exists_rat_btwn hs
  have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq.le
  have hval : (ratTime q : ℝ) = q := Real.coe_toNNReal _ hq0
  have hqt' : ratTime q < t := by
    rw [← NNReal.coe_lt_coe, hval]
    exact hqt
  have hdist : dist (ratTime q) t < δ := by
    change dist (ratTime q : ℝ) (t : ℝ) < δ
    rw [hval, Real.dist_eq, abs_of_neg (sub_neg.mpr hqt)]
    have hlow := (le_max_right 0 ((t : ℝ) - δ)).trans_lt hq
    linarith
  have hqval : (b.val : ℝ) < x (ratTime q) := by
    have h := hclose hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  obtain ⟨r, hqr, hrt⟩ := exists_ratTime_btwn hqt'
  exact ⟨(q, r), by simp [pathTime, hqr, hqval, hrt]⟩

private theorem path_witnessedTime {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : x 0 = 0)
    {a : ℝ} (ha : 0 < a) :
    witnessedTime (pathTime (a := a) x) = firstHit x a := by
  classical
  have hlower := limitTime_ge_firstHit (a := a) hc
  by_cases hhit : ({t | a ≤ x t} : Set ℝ≥0).Nonempty
  · let T := sInf {t : ℝ≥0 | a ≤ x t}
    have hT : a ≤ x T :=
      (isClosed_le continuous_const hc).csInf_mem hhit (OrderBot.bddBelow _)
    have hTpos : 0 < T := by
      by_contra! hz
      have he : T = 0 := le_antisymm hz zero_le
      rw [he, h0] at hT
      exact (not_le_of_gt ha) hT
    have he : firstHit x a = (T : ℝ≥0∞) := by simp only [firstHit, if_pos hhit, T]
    have hw (b : Levels a) := before_hit_witness hc hTpos hT b
    have hu : limitTime (pathTime (a := a) x) ≤ (T : ℝ≥0∞) := by
      refine iSup_le fun b => ?_
      obtain ⟨p, hp⟩ := hw b
      exact (iInf_le (pathTime x b) p).trans hp.le
    have hW : hasWitnesses (pathTime (a := a) x) := fun b => by
      obtain ⟨p, hp⟩ := hw b
      exact ⟨p, hp.trans_le (he ▸ hlower)⟩
    exact (if_pos hW).trans (le_antisymm (he ▸ hu) hlower)
  · have he : firstHit x a = ⊤ := by simp only [firstHit, if_neg hhit]
    have hL : limitTime (pathTime (a := a) x) = ⊤ := top_le_iff.mp (he ▸ hlower)
    simp [witnessedTime, hL, he]

private theorem raw_event_version {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
    (hA : AugmentedAdapted F P A) {a : ℝ} (b : Levels a) (p : ℚ × ℚ) :
    ∃ E : Set Ω, MeasurableSet[F (ratTime p.2)] E ∧
      ∀ᵐ ω ∂P, ω ∈ E ↔ ratTime p.1 < ratTime p.2 ∧ (b.val : ℝ) < A (ratTime p.1) ω := by
  by_cases hp : ratTime p.1 < ratTime p.2
  · obtain ⟨E, hm, he⟩ :=
      hA (ratTime p.1) (ratTime p.2) hp (Ioi (b.val : ℝ)) measurableSet_Ioi
    refine ⟨E, hm, ?_⟩
    filter_upwards [he] with ω hω
    change (ω ∈ E) = ((b.val : ℝ) < A (ratTime p.1) ω) at hω
    simpa only [hp, true_and] using Iff.of_eq hω
  · exact ⟨∅, @MeasurableSet.empty Ω (F (ratTime p.2)), Filter.Eventually.of_forall fun ω => by simp [hp]⟩

private noncomputable def rawTime {Ω : Type} (p : ℚ × ℚ) (E : Set Ω) (ω : Ω) :
    ℝ≥0∞ := by
  classical
  exact if ω ∈ E then (ratTime p.2 : ℝ≥0∞) else ⊤

private theorem measurable_restrict_rawTime {Ω : Type} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {p : ℚ × ℚ} {E : Set Ω}
    (hm : MeasurableSet[F (ratTime p.2)] E) (t : ℝ≥0) :
    Measurable[F t] (fun ω =>
      if rawTime p E ω ≤ (t : ℝ≥0∞) then rawTime p E ω else ⊤) := by
  classical
  by_cases ht : ratTime p.2 ≤ t
  · convert (measurable_const.piecewise (F.mono ht _ hm) measurable_const :
        Measurable[F t] (E.piecewise (fun _ => (ratTime p.2 : ℝ≥0∞)) (fun _ => ⊤))) using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp [rawTime, Set.piecewise, hω, ht]
  · convert (measurable_const : Measurable[F t] (fun _ : Ω => (⊤ : ℝ≥0∞))) using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp [rawTime, hω, ht]

end OMA.P_mo_115772

open OMA.P_mo_115772 in
theorem OMA.solution : type_of% @OMA.S_mo_115772.main := by
  classical
  intro Ω m P hP F A hA hpaths a ha
  choose E hE hEQ using fun (b : Levels a) (p : ℚ × ℚ) => raw_event_version hA b p
  let U (ω : Ω) (b : Levels a) (p : ℚ × ℚ) := rawTime p (E b p) ω
  refine ⟨fun ω => witnessedTime (U ω), ?_, ?_⟩
  · intro t
    have hm := measurable_witnessedTime
      (m := F t) (U := fun b p ω => restrictTimes (U ω) t b p)
      fun b p => measurable_restrict_rawTime (hE b p) t
    convert hm (measurableSet_Iic (a := (t : ℝ≥0∞))) using 1
    ext ω
    exact witnessedTime_le_iff (U ω) t
  · have he : ∀ᵐ ω ∂P, ∀ (b : Levels a) (p : ℚ × ℚ),
        ω ∈ E b p ↔ ratTime p.1 < ratTime p.2 ∧ (b.val : ℝ) < A (ratTime p.1) ω :=
      ae_all_iff.2 fun b => ae_all_iff.2 (hEQ b)
    filter_upwards [hpaths, he] with ω hω hEω
    have hU : U ω = pathTime (a := a) (fun t => A t ω) := by
      funext b p
      simp [U, rawTime, pathTime, hEω b p]
    simpa only [hU] using path_witnessedTime hω.2 hω.1 ha
