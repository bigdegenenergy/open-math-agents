import OMAStatements.S_arxiv_2311_02464

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval Classical

namespace OMA.P_arxiv_2311_02464

open OMA.S_arxiv_2311_02464

abbrev Coins := ℕ → Bool
abbrev Trial := Coins × I

noncomputable def half : I := ⟨1 / 2, by norm_num⟩

noncomputable def coin : Measure Bool := bernoulliMeasure false true half

noncomputable instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

noncomputable def coins : Measure Coins := Measure.infinitePi (fun _ : ℕ => coin)

noncomputable instance : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

noncomputable def trial : Measure Trial := coins.prod volume

noncomputable instance : IsProbabilityMeasure trial := by
  unfold trial
  infer_instance

/-- A slow first segment followed by a fast second segment. -/
def pattern (k i : ℕ) : Bool := if i < 6 * k then false else true

def event (k : ℕ) : Set Coins :=
  Set.pi (↑(Finset.range (8 * k)) : Set ℕ) (fun i => {pattern k i})

noncomputable def prob (k : ℕ) : ℝ := (1 / 2) ^ (8 * k)

lemma event_meas (k : ℕ) : MeasurableSet (event k) := by
  apply MeasurableSet.pi
  · exact (Finset.range _).countable_toSet
  · exact fun _ _ => measurableSet_singleton _

lemma event_real (k : ℕ) : coins.real (event k) = prob k := by
  classical
  have hcoin (z : Bool) : coin {z} = ENNReal.ofReal (1 / 2) := by
    have hr : coin.real {z} = 1 / 2 := by
      unfold coin
      cases z
      · rw [bernoulliMeasure_real_apply_of_mem_of_notMem half
          (measurableSet_singleton _) (by simp) (by decide)]
        rfl
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem half
          (measurableSet_singleton _) (by decide) (by simp)]
        norm_num [half]
    rw [← hr, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  unfold coins event Measure.real
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [hcoin, prob, ENNReal.toReal_pow]

lemma prob_pos (k : ℕ) : 0 < prob k := by
  unfold prob
  positivity

lemma prob_lt_one {k : ℕ} (hk : 0 < k) : prob k < 1 := by
  unfold prob
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

lemma event_compl_real (k : ℕ) : coins.real (event k)ᶜ = 1 - prob k := by
  rw [measureReal_compl (event_meas k), event_real]
  simp [Measure.real]

noncomputable def length (k : ℕ) (z : Bool) : ℝ :=
  (if z then 3 else 1) / (12 * (k : ℝ))

noncomputable def step (k i : ℕ) (ω : Trial) : ℝ :=
  length k (ω.1 i)

lemma length_meas (k : ℕ) : Measurable (length k) := measurable_of_countable _

lemma step_meas (k i : ℕ) : Measurable (step k i) :=
  (length_meas k).comp ((measurable_pi_apply i).comp measurable_fst)

lemma trial_fst : trial.map Prod.fst = coins := by
  simp [trial]

lemma step_law (k i : ℕ) : trial.map (step k i) = coin.map (length k) := by
  let f : Coins → Bool := fun w => w i
  have hf : Measurable f := measurable_pi_apply i
  change trial.map ((length k ∘ f) ∘ Prod.fst) = _
  rw [← Measure.map_map ((length_meas k).comp hf) measurable_fst, trial_fst,
    ← Measure.map_map (length_meas k) hf]
  change (coins.map (fun w : Coins => w i)).map (length k) = _
  rw [coins, Measure.infinitePi_map_eval]

lemma step_indep (k : ℕ) : iIndepFun (step k) trial := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (step_meas k)).2
  let F : Coins → ℕ → ℝ := fun w i => length k (w i)
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun i => (length_meas k).comp (measurable_pi_apply i)
  have h : iIndepFun (fun i (w : Coins) => length k (w i)) coins := by
    unfold coins
    exact iIndepFun_infinitePi (fun _ => length_meas k)
  change trial.map (F ∘ Prod.fst) = _
  rw [← Measure.map_map hF measurable_fst, trial_fst]
  have hmeas (i : ℕ) : Measurable (fun w : Coins => length k (w i)) :=
    (length_meas k).comp (measurable_pi_apply i)
  calc
    coins.map F = Measure.infinitePi
        (fun i => coins.map (fun w : Coins => length k (w i))) :=
      h.map_fun_eq_infinitePi_map hmeas
    _ = _ := by
      congr 1
      funext i
      rw [step_law]
      let f : Coins → Bool := fun w => w i
      have hf : Measurable f := measurable_pi_apply i
      change coins.map (length k ∘ f) = _
      rw [← Measure.map_map (length_meas k) hf]
      change (coins.map (fun w : Coins => w i)).map (length k) = _
      rw [coins, Measure.infinitePi_map_eval]

lemma step_mean {k : ℕ} (hk : 0 < k) (i : ℕ) :
    ∫ w, step k i w ∂trial = 1 / (6 * (k : ℝ)) := by
  calc
    _ = ∫ x, id x ∂trial.map (step k i) :=
      (integral_map (step_meas k i).aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ z, length k z ∂coin := by
      rw [step_law]
      exact integral_map (length_meas k).aemeasurable measurable_id.aestronglyMeasurable
    _ = _ := by
      rw [coin, integral_bernoulliMeasure]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      norm_num [half, length, smul_eq_mul]
      field_simp
      <;> ring

lemma step_bounds {k : ℕ} (hk : 0 < k) (i : ℕ) (w : Trial) :
    1 / (12 * (k : ℝ)) ≤ step k i w ∧ step k i w ≤ 2 / (6 * (k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdiv : (2 : ℝ) / (6 * k) = 4 / (12 * k) := by
    field_simp
    <;> ring
  rw [hdiv]
  unfold step length
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    cases w.1 i <;> norm_num

lemma arrival_meas (k j : ℕ) : Measurable (arrival (step k) j) := by
  unfold arrival
  exact Finset.measurable_sum _ fun i _ => step_meas k i

lemma arrival_strict {k : ℕ} (hk : 0 < k) (w : Trial) :
    StrictMono (fun j => arrival (step k) j w) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [arrival, Finset.sum_range_succ]
  have hp : 0 < 1 / (12 * (k : ℝ)) := by positivity
  linarith [(step_bounds hk j w).1]

lemma stops {k : ℕ} (hk : 0 < k) (w : Trial) :
    ∃ m, 1 < arrival (step k) (m + 1) w := by
  refine ⟨12 * k, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    1 < (↑(12 * k + 1) : ℝ) * (1 / (12 * (k : ℝ))) := by
      push_cast
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      linarith
    _ = ∑ _i ∈ Finset.range (12 * k + 1), 1 / (12 * (k : ℝ)) := by simp
    _ ≤ arrival (step k) (12 * k + 1) w :=
      Finset.sum_le_sum fun i _ => (step_bounds hk i w).1

noncomputable def count {k : ℕ} (hk : 0 < k) (w : Trial) : ℕ :=
  Nat.find (stops hk w)

lemma count_spec {k : ℕ} (hk : 0 < k) (w : Trial) :
    0 < count hk w ∧ arrival (step k) (count hk w) w ≤ 1 ∧
      1 < arrival (step k) (count hk w + 1) w := by
  have hafter := Nat.find_spec (stops hk w)
  change 1 < arrival (step k) (count hk w + 1) w at hafter
  have hpos : 0 < count hk w := by
    by_contra! hz
    have hz' : count hk w = 0 := by omega
    rw [hz'] at hafter
    simp [arrival] at hafter
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hb := (step_bounds hk 0 w).2
    have : 2 / (6 * (k : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  refine ⟨hpos, ?_, hafter⟩
  have h := Nat.find_min (stops hk w) (show count hk w - 1 < count hk w by omega)
  change ¬ 1 < arrival (step k) (count hk w - 1 + 1) w at h
  rwa [Nat.sub_add_cancel hpos, not_lt] at h

lemma count_eq_iff {k : ℕ} (hk : 0 < k) (w : Trial) (j : ℕ) :
    count hk w = j ↔ arrival (step k) j w ≤ 1 ∧ 1 < arrival (step k) (j + 1) w := by
  constructor
  · rintro rfl
    exact (count_spec hk w).2
  · rintro ⟨hj, hn⟩
    have h := count_spec hk w
    have hmono := (arrival_strict hk w).monotone
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · exact (not_lt_of_ge hj) (h.2.2.trans_le (hmono (by omega)))
    · exact (not_lt_of_ge h.2.1) (hn.trans_le (hmono (by omega)))

lemma count_meas {k : ℕ} (hk : 0 < k) : Measurable (count hk) := by
  apply measurable_to_countable'
  intro j
  have h : (count hk) ⁻¹' {j} =
      (arrival (step k) j) ⁻¹' Iic 1 ∩ (arrival (step k) (j + 1)) ⁻¹' Ioi 1 := by
    ext w
    exact count_eq_iff hk w j
  rw [h]
  exact ((arrival_meas k j) measurableSet_Iic).inter
    ((arrival_meas k (j + 1)) measurableSet_Ioi)

lemma early_arrival {k j : ℕ} {w : Trial} (he : w.1 ∈ event k) (hj : j ≤ 6 * k) :
    arrival (step k) j w = (j : ℝ) * (1 / (12 * (k : ℝ))) := by
  unfold arrival
  calc
    _ = ∑ _i ∈ Finset.range j, 1 / (12 * (k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hbit : w.1 i = false := by
        have hm := he i (show i ∈ (↑(Finset.range (8 * k)) : Set ℕ) from
          Finset.mem_range.mpr (by omega))
        simpa [pattern, show i < 6 * k by omega] using hm
      simp [step, length, hbit]
    _ = _ := by simp

lemma event_count {k : ℕ} (hk : 0 < k) {w : Trial} (he : w.1 ∈ event k) :
    count hk w = 8 * k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have htotal : arrival (step k) (8 * k) w = 1 := by
    have hsplit : 8 * k = 6 * k + 2 * k := by omega
    rw [hsplit]
    unfold arrival
    rw [Finset.sum_range_add]
    change arrival (step k) (6 * k) w + _ = _
    rw [early_arrival he le_rfl]
    have hlast : (∑ i ∈ Finset.range (2 * k), step k (6 * k + i) w) =
        (↑(2 * k) : ℝ) * (3 / (12 * (k : ℝ))) := by
      calc
        _ = ∑ _i ∈ Finset.range (2 * k), 3 / (12 * (k : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hbit : w.1 (6 * k + i) = true := by
            have hm := he (6 * k + i) (show 6 * k + i ∈ (↑(Finset.range (8 * k)) : Set ℕ) from
              Finset.mem_range.mpr (by omega))
            simpa [pattern, show ¬6 * k + i < 6 * k by omega] using hm
          simp [step, length, hbit]
        _ = _ := by simp
    rw [hlast]
    push_cast
    field_simp
    <;> ring
  refine (count_eq_iff hk w _).2 ⟨htotal.le, ?_⟩
  rw [← htotal]
  exact arrival_strict hk w (show 8 * k < 8 * k + 1 by omega)

lemma event_sample {k : ℕ} (hk : 0 < k) {w : Trial} (he : w.1 ∈ event k) :
    arrival (step k) ((count hk w - 1) / 2 + 1) w = 1 / 3 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [event_count hk he, show (8 * k - 1) / 2 + 1 = 4 * k by omega,
    early_arrival he (by omega)]
  push_cast
  field_simp
  <;> ring

/-- Allocate the bottom interval of the midpoint law to the slow-start event. -/
noncomputable def midpoint (k : ℕ) (w : Trial) : ℝ :=
  if w.1 ∈ event k then prob k * (w.2 : ℝ)
  else prob k + (1 - prob k) * (w.2 : ℝ)

noncomputable def field (k : ℕ) (q : ℝ × Trial) : ℝ :=
  midpoint k q.2 + (6 * prob k) * (q.1 - 1 / 2)

lemma midpoint_meas (k : ℕ) : Measurable (midpoint k) := by
  classical
  unfold midpoint
  exact Measurable.ite (measurable_fst (event_meas k)) (by fun_prop) (by fun_prop)

lemma field_meas (k : ℕ) : Measurable (field k) := by
  unfold field
  exact ((midpoint_meas k).comp measurable_snd).add (by fun_prop)

lemma midpoint_bounds {k : ℕ} (hk : 0 < k) (w : Trial) :
    0 ≤ midpoint k w ∧ midpoint k w ≤ 1 := by
  have hp := prob_pos k
  have hq := prob_lt_one hk
  have hu := w.2.2.1
  have hv := w.2.2.2
  unfold midpoint
  split_ifs <;> constructor <;> nlinarith

lemma field_bound {k : ℕ} (hk : 0 < k) (r : ℝ) (hr : r ∈ Icc 0 1) (w : Trial) :
    |field k (r, w)| ≤ 4 := by
  have hp := prob_pos k
  have hq := prob_lt_one hk
  obtain ⟨hu, hv⟩ := midpoint_bounds hk w
  obtain ⟨hr₀, hr₁⟩ := hr
  rw [abs_le]
  unfold field
  constructor <;> dsimp <;> nlinarith

lemma field_lipschitz (k : ℕ) (r t : ℝ) (w : Trial) :
    |field k (r, w) - field k (t, w)| = (6 * prob k) * |r - t| := by
  have hp := prob_pos k
  have heq : field k (r, w) - field k (t, w) = (6 * prob k) * (r - t) := by
    unfold field
    dsimp
    ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]

lemma interval_volume_le (u v : ℝ) (h : u ≤ v) :
    (volume : Measure I).real {z : I | (z : ℝ) ∈ Ioc u v} ≤ v - u := by
  rw [Measure.real, unitInterval.volume_apply]
  have hsub : Subtype.val '' {z : I | (z : ℝ) ∈ Ioc u v} ⊆ Ioc u v := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  have hm := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [Real.volume_Ioc] at hm
  exact (ENNReal.toReal_mono (by simp) hm).trans_eq (ENNReal.toReal_ofReal (sub_nonneg.mpr h))

lemma midpoint_density {k : ℕ} (hk : 0 < k) (u v : ℝ) (huv : u ≤ v) :
    trial.real {w | field k (1 / 2, w) ∈ Ioc u v} ≤ 2 * (v - u) := by
  classical
  let p := prob k
  have hp : 0 < p := prob_pos k
  have hq : 0 < 1 - p := sub_pos.mpr (prob_lt_one hk)
  let U : Set I := {z | (z : ℝ) ∈ Ioc (u / p) (v / p)}
  let V : Set I := {z | (z : ℝ) ∈ Ioc ((u - p) / (1 - p)) ((v - p) / (1 - p))}
  have hsub : {w : Trial | field k (1 / 2, w) ∈ Ioc u v} ⊆
      (event k ×ˢ U) ∪ ((event k)ᶜ ×ˢ V) := by
    intro w hw
    change field k (1 / 2, w) ∈ Ioc u v at hw
    simp only [field, sub_self, mul_zero, add_zero, midpoint] at hw
    by_cases he : w.1 ∈ event k
    · rw [if_pos he] at hw
      left
      refine ⟨he, ?_, ?_⟩
      · exact (div_lt_iff₀ hp).2 (by linarith [hw.1])
      · exact (le_div_iff₀ hp).2 (by linarith [hw.2])
    · rw [if_neg he] at hw
      right
      refine ⟨he, ?_, ?_⟩
      · exact (div_lt_iff₀ hq).2 (by linarith [hw.1])
      · exact (le_div_iff₀ hq).2 (by linarith [hw.2])
  have hU : (volume : Measure I).real U ≤ v / p - u / p :=
    interval_volume_le _ _ (div_le_div_of_nonneg_right huv hp.le)
  have hV : (volume : Measure I).real V ≤ (v - p) / (1 - p) - (u - p) / (1 - p) :=
    interval_volume_le _ _ (div_le_div_of_nonneg_right (by linarith) hq.le)
  calc
    _ ≤ trial.real ((event k ×ˢ U) ∪ ((event k)ᶜ ×ˢ V)) := measureReal_mono hsub
    _ ≤ trial.real (event k ×ˢ U) + trial.real ((event k)ᶜ ×ˢ V) := measureReal_union_le _ _
    _ = p * (volume : Measure I).real U + (1 - p) * (volume : Measure I).real V := by
      simp only [trial, measureReal_prod_prod, event_real, event_compl_real, p]
    _ ≤ p * (v / p - u / p) + (1 - p) * ((v - p) / (1 - p) - (u - p) / (1 - p)) :=
      add_le_add (mul_le_mul_of_nonneg_left hU hp.le) (mul_le_mul_of_nonneg_left hV hq.le)
    _ = _ := by
      field_simp
      <;> ring

lemma true_cdf_zero {k : ℕ} (hk : 0 < k) :
    cdf trial (fun w => field k (1 / 2, w)) 0 = 0 := by
  classical
  have hp := prob_pos k
  have hq := prob_lt_one hk
  have hsub : {w : Trial | field k (1 / 2, w) ≤ 0} ⊆
      (univ : Set Coins) ×ˢ ({0} : Set I) := by
    intro w hw
    have hw₀ := w.2.2.1
    change field k (1 / 2, w) ≤ 0 at hw
    simp only [field, sub_self, mul_zero, add_zero, midpoint] at hw
    refine ⟨mem_univ _, ?_⟩
    rw [mem_singleton_iff]
    apply Subtype.ext
    change (w.2 : ℝ) = 0
    split_ifs at hw <;> nlinarith
  refine le_antisymm (le_trans (measureReal_mono hsub) ?_) measureReal_nonneg
  simp [trial, Measure.real]

lemma estimated_cdf_ge {k : ℕ} (hk : 0 < k) :
    prob k ≤ cdf trial
      (fun w => field k (arrival (step k) ((count hk w - 1) / 2 + 1) w, w)) 0 := by
  have hsub : event k ×ˢ (univ : Set I) ⊆
      {w : Trial | field k (arrival (step k) ((count hk w - 1) / 2 + 1) w, w) ≤ 0} := by
    rintro w ⟨he, _⟩
    change field k (arrival (step k) ((count hk w - 1) / 2 + 1) w, w) ≤ 0
    rw [event_sample hk he]
    have hw := w.2.2.2
    have hp := prob_pos k
    simp [field, midpoint, he]
    nlinarith
  calc
    prob k = trial.real (event k ×ˢ (univ : Set I)) := by
      simp [trial, measureReal_prod_prod, event_real]
    _ ≤ _ := measureReal_mono hsub

/-- With a large rate, the claimed upper bound is smaller than the event mass. -/
lemma bound_small (C : ℝ) (hC : 0 ≤ C) {k : ℕ} (hk : 0 < k)
    (hkC : C ≤ (k : ℝ)) (hkl : (4096 : ℝ) ≤ k) :
    let A := (6 * prob k) * (2 / (6 * (k : ℝ))) * Real.sqrt ((6 * (k : ℝ) + 1) / 4 + C)
    A ^ 2 / (1 : ℝ) ^ 2 + 2 * 2 * A < prob k := by
  dsimp
  let p := prob k
  let R := (6 * (k : ℝ) + 1) / 4 + C
  let A := (6 * p) * (2 / (6 * (k : ℝ))) * Real.sqrt R
  change A ^ 2 / (1 : ℝ) ^ 2 + 2 * 2 * A < p
  have hp : 0 < p := prob_pos k
  have hp₁ : p < 1 := prob_lt_one hk
  have hk' : (0 : ℝ) < k := by positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRle : R ≤ 3 * (k : ℝ) := by dsimp [R]; linarith
  have hr : Real.sqrt R ≤ (k : ℝ) / 32 := by
    have hs := Real.sq_sqrt hR
    have hn := Real.sqrt_nonneg R
    apply le_of_not_gt
    intro hh
    have hs' := mul_self_lt_mul_self (show 0 ≤ (k : ℝ) / 32 by positivity) hh
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 4096 by linarith) hk'.le]
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have ha' : A ≤ p / 16 := by
    calc
      A ≤ (6 * p) * (2 / (6 * (k : ℝ))) * ((k : ℝ) / 32) := by
        dsimp [A]
        gcongr
      _ = _ := by field_simp <;> ring
  have ha₁ : A ≤ 1 := by linarith
  have hsq := mul_nonneg ha (sub_nonneg.mpr ha₁)
  norm_num
  nlinarith

end OMA.P_arxiv_2311_02464

open OMA.P_arxiv_2311_02464 OMA.S_arxiv_2311_02464 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_02464.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max C (4096 : ℝ))
  have hkC : C ≤ (k : ℝ) := (le_max_left _ _).trans hk.le
  have hkl : (4096 : ℝ) ≤ k := (le_max_right _ _).trans hk.le
  have hk₀ : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hn : (0 : ℝ) < 6 * (k : ℝ) := by positivity
  have hp : 0 < prob k := prob_pos k
  have hh := h Trial trial (6 * (k : ℝ)) (6 * prob k) 2 4 (step k) (count hk₀) (field k)
    hn (by positivity) (by norm_num) (by norm_num) (step_meas k) (step_indep k)
    (fun i => (step_law k i).trans (step_law k 0).symm) (step_mean hk₀)
    (fun i w => ⟨lt_of_lt_of_le (by positivity) (step_bounds hk₀ i w).1,
      (step_bounds hk₀ i w).2⟩)
    (count_meas hk₀) (count_spec hk₀) (field_meas k) (field_bound hk₀)
    (fun r _ t _ w => (field_lipschitz k r t w).le) (midpoint_density hk₀)
    0 1 (by norm_num)
  dsimp at hh
  rw [true_cdf_zero hk₀, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ cdf trial _ 0 from measureReal_nonneg)] at hh
  exact (not_lt_of_ge ((estimated_cdf_ge hk₀).trans hh)) (bound_small C hC hk₀ hkC hkl)
