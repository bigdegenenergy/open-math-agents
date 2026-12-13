import OMAStatements.S_mo_188257

-- Credit: @bigdegenenergy
namespace OMA.R_mo_188257_R1

open Set Filter MeasureTheory
open scoped Topology
open OMA.S_mo_188257 (IsLebesguePoint)

/-- A flat-topped pulse can have small mass and a large power integral on its plateau. -/
def H1 : Prop :=
  ∀ u v ε q B : ℝ, u < v → 0 < ε → 1 < q →
    ∃ (g : ℝ → ℝ) (l r A : ℝ),
      Continuous g ∧ (∀ t, 0 ≤ g t) ∧ Function.support g ⊆ Ioo u v ∧
      u < l ∧ l < r ∧ r < v ∧ 1 ≤ A ∧ (∀ t ∈ Icc l r, g t = A) ∧
      (∫ t, g t) ≤ ε ∧ B ≤ A ^ q * (r - l)

/-- Pasting into shrinking disjoint shells, with a summable bound on the weighted masses. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℝ) (g : ℕ → ℝ → ℝ),
    StrictAnti a → (∀ n, 0 < a n) → a 0 ≤ 1 → Tendsto a atTop (𝓝 0) →
    (∀ n, Continuous (g n)) → (∀ n t, 0 ≤ g n t) →
    (∀ n, Function.support (g n) ⊆ Ioo (a (n + 1)) (a n)) →
    (Summable fun n => (∫ t, g n t) / a (n + 1)) →
    ∃ f : ℝ → ℝ, Integrable f volume ∧ Integrable (fun t => f t / |t|) volume ∧
      f 0 = 0 ∧ (∀ t, 0 ≤ f t) ∧ (∀ t ≠ 0, ContinuousAt f t) ∧
      (∀ n t, t ∈ Ioo (a (n + 1)) (a n) → f t = g n t)

/-- At a point of continuity, averages of the absolute oscillation tend to zero. -/
def H3 : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), Integrable f volume → ContinuousAt f x → IsLebesguePoint f x

/-- Integrability of the oscillation divided by distance also controls those averages. -/
def H4 : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), Integrable f volume →
    Integrable (fun t => |f t - f x| / |t - x|) volume → IsLebesguePoint f x

section

private lemma pulse_exists : H1 := by
  intro u v ε q B huv hε hq
  let c := (u + v) / 2
  let δ := min ((v - u) / 8) (ε / 4)
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by linarith) (by linarith)
  have hδv : δ ≤ (v - u) / 8 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  have htop := tendsto_atTop.1 (tendsto_rpow_atTop (sub_pos.mpr hq)) (B / (2 * δ))
  obtain ⟨L, hL⟩ := eventually_atTop.1 htop
  let A := max 1 L
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hgrowth : B / (2 * δ) ≤ A ^ (q - 1) := hL A (le_max_right _ _)
  let d := δ / A
  have hd : 0 < d := div_pos hδ hApos
  have hdδ : d ≤ δ := (div_le_iff₀ hApos).2 (by nlinarith)
  have hdA : d * A = δ := div_mul_cancel₀ _ hApos.ne'
  have hleft : u < c - 2 * d := by dsimp [c]; linarith
  have hright : c + 2 * d < v := by dsimp [c]; linarith
  let g : ℝ → ℝ := fun t => A * max 0 (min 1 (2 - |t - c| / d))
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (t : ℝ) : 0 ≤ g t := mul_nonneg hApos.le (le_max_left _ _)
  have hgA (t : ℝ) : g t ≤ A := by
    change A * max 0 (min 1 (2 - |t - c| / d)) ≤ A
    simpa using mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) hApos.le
  have hzero (t : ℝ) (ht : t ∉ Icc (c - 2 * d) (c + 2 * d)) : g t = 0 := by
    have habs : 2 * d ≤ |t - c| := by
      by_contra! h
      have hh := abs_lt.mp h
      exact ht ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hdiv : 2 ≤ |t - c| / d := (le_div_iff₀ hd).2 habs
    have hmin : min 1 (2 - |t - c| / d) ≤ 0 := (min_le_right _ _).trans (by linarith)
    simp [g, max_eq_left hmin]
  refine ⟨g, c-d, c+d, A, hg, hgn, ?_, by linarith, by linarith, by linarith, hA, ?_, ?_, ?_⟩
  · intro t ht
    have hmem : t ∈ Icc (c - 2 * d) (c + 2 * d) := by
      by_contra h
      exact ht (hzero t h)
    exact ⟨hleft.trans_le hmem.1, hmem.2.trans_lt hright⟩
  · intro t ht
    have habs : |t - c| ≤ d := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiv : |t - c| / d ≤ 1 := (div_le_iff₀ hd).2 (by simpa using habs)
    have hle : (1 : ℝ) ≤ 2 - |t - c| / d := by linarith
    simp [g, min_eq_left hle]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    calc
      (∫ t in Icc (c - 2*d) (c + 2*d), g t) ≤
          ∫ _ in Icc (c - 2*d) (c + 2*d), A :=
        setIntegral_mono_of_nonneg (fun t _ => hgn t) (fun t _ => hgA t)
          (integrableOn_const measure_Icc_lt_top.ne)
      _ = (4 * d) * A := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
      _ ≤ ε := by nlinarith
  · have hB := (div_le_iff₀ (show 0 < 2 * δ by positivity)).1 hgrowth
    rw [show q = (q - 1) + 1 by ring, Real.rpow_add hApos, Real.rpow_one]
    calc
      B ≤ A ^ (q - 1) * (2 * δ) := hB
      _ = A ^ (q - 1) * A * (c + d - (c - d)) := by rw [← hdA]; ring

private lemma paste_shells : H2 := by
  classical
  intro a g ha hap ha1 ha0 hg hgn hgs hsum
  let s : ℕ → Set ℝ := fun n => Ioo (a (n+1)) (a n)
  let f : ℝ → ℝ := fun t => ∑' n, g n t
  let w : ℝ → ℝ := fun t => f t / |t|
  have hzero (n : ℕ) (t : ℝ) (ht : t ∉ s n) : g n t = 0 := by
    by_contra hh
    exact ht (hgs n hh)
  have hout (t : ℝ) (ht : t ∉ ⋃ n, s n) : f t = 0 := by
    have hz (n : ℕ) : g n t = 0 := hzero n t (fun h => ht (mem_iUnion.2 ⟨n, h⟩))
    simp [f, hz]
  have hfg (n : ℕ) (t : ℝ) (ht : t ∈ s n) : f t = g n t := by
    apply tsum_eq_single n
    intro m hm
    apply hzero m t
    intro ht'
    rcases lt_or_gt_of_ne hm with h | h
    · exact (not_lt_of_ge (ht.2.le.trans (ha.antitone (Nat.succ_le_of_lt h)))) ht'.1
    · exact (not_lt_of_ge (ht'.2.le.trans (ha.antitone (Nat.succ_le_of_lt h)))) ht.1
  have hfpos (t : ℝ) : 0 ≤ f t := tsum_nonneg (fun n => hgn n t)
  have hwpos (t : ℝ) : 0 ≤ w t := div_nonneg (hfpos t) (abs_nonneg _)
  have hfm : AEStronglyMeasurable f volume :=
    AEStronglyMeasurable.tsum (fun n => (hg n).aestronglyMeasurable)
  have hwm : AEStronglyMeasurable w volume := hfm.div₀ continuous_abs.aestronglyMeasurable
  have hgi (n : ℕ) : Integrable (g n) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (a (n+1)) (a n))
      ((hgs n).trans Ioo_subset_Icc_self)).1
    exact (hg n).continuousOn.integrableOn_compact isCompact_Icc
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ s n) : w t ≤ g n t / a (n+1) := by
    have htpos : 0 < t := (hap _).trans ht.1
    rw [show w t = f t / |t| by rfl, hfg n t ht, abs_of_pos htpos]
    exact div_le_div_of_nonneg_left (hgn n t) (hap _) ht.1.le
  have hwi : Integrable w volume := by
    apply (integrableOn_iff_integrable_of_support_subset (s := ⋃ n, s n) ?_).1
    · apply integrableOn_iUnion_of_summable_integral_norm
      · intro n
        refine ((hgi n).div_const (a (n+1))).integrableOn.mono' (hwm.mono_measure Measure.restrict_le_self) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (s n))] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hwpos t)]
        exact hbound n t ht
      · apply hsum.of_nonneg_of_le
        · exact fun n => integral_nonneg (fun t => norm_nonneg (w t))
        · intro n
          have hle : (∫ t in s n, ‖w t‖) ≤ ∫ t in s n, g n t / a (n+1) :=
            setIntegral_mono_of_nonneg (fun t _ => norm_nonneg _) (fun t ht => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hwpos t)]
              exact hbound n t ht) ((hgi n).div_const _).integrableOn
          have heq : (∫ t in s n, g n t / a (n+1)) = ∫ t, g n t / a (n+1) :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [hzero n t ht])
          rw [heq, integral_div] at hle
          exact hle
    · intro t ht
      by_contra h
      exact ht (show w t = 0 by simp [w, hout t h])
  have hfi : Integrable f volume := by
    refine hwi.mono' hfm (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfpos t)]
    by_cases ht : t ∈ ⋃ n, s n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 ht
      have htpos : 0 < t := (hap _).trans hn.1
      have ht1 : t ≤ 1 := hn.2.le.trans ((ha.antitone (Nat.zero_le n)).trans ha1)
      change f t ≤ f t / |t|
      rw [abs_of_pos htpos, le_div_iff₀ htpos]
      simpa using mul_le_mul_of_nonneg_left ht1 (hfpos t)
    · rw [hout t ht]
      exact hwpos t
  refine ⟨f, hfi, hwi, hout 0 ?_, hfpos, ?_, hfg⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact (not_lt_of_ge (hap _).le) hn.1
  · intro t ht
    rcases lt_or_gt_of_ne ht with hn | hp
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hn] with x hx
      apply hout
      intro h
      obtain ⟨n, hxn⟩ := mem_iUnion.1 h
      exact (not_lt_of_ge ((hap _).trans hxn.1).le) hx
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (ha0.eventually (gt_mem_nhds (half_pos hp)))
      have hc : Continuous (fun x => ∑ n ∈ Finset.range N, g n x) :=
        continuous_finsetSum _ (fun n _ => hg n)
      apply hc.continuousAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (half_lt_self hp)] with x hx
      apply tsum_eq_sum
      intro n hn
      have hx' : t / 2 < x := hx
      have hnN : N ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.2 h))
      exact hzero n x (fun h => lt_irrefl _ (hx'.trans (h.2.trans (hN n hnN))))

private lemma oscillation_integrable {f : ℝ → ℝ} (hf : Integrable f volume) (x r : ℝ) :
    IntegrableOn (fun t => |f t - f x|) (Ioo (x-r) (x+r)) volume :=
  (hf.integrableOn.sub (integrableOn_const (C := f x) measure_Ioo_lt_top.ne)).abs

private lemma continuous_point : H3 := by
  intro f x hf hc
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrδ
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrδ
  have hint : (∫ t in Ioo (x-r) (x+r), |f t - f x|) ≤ (2 * r) * (ε / 2) := by
    calc
      (∫ t in Ioo (x-r) (x+r), |f t - f x|) ≤ ∫ _ in Ioo (x-r) (x+r), ε / 2 :=
        setIntegral_mono_on (oscillation_integrable hf x r)
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
          (fun t ht => by
            have hdist : dist t x < δ := by
              rw [Real.dist_eq]
              exact (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hrδ
            simpa only [Real.dist_eq] using (hδf hdist).le)
      _ = (2 * r) * (ε / 2) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
        ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg (fun t => abs_nonneg _)))]
  calc
    (2*r)⁻¹ * (∫ t in Ioo (x-r) (x+r), |f t - f x|) ≤ ε / 2 := by
      simpa only [← mul_assoc, inv_mul_cancel₀ (show 2 * r ≠ 0 by positivity), one_mul] using
        mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (2*r)⁻¹)
    _ < ε := by linarith

private lemma weighted_point : H4 := by
  intro f x hf hw
  let w : ℝ → ℝ := fun t => |f t - f x| / |t - x|
  let s : ℝ → Set ℝ := fun r => Ioo (x-r) (x+r)
  have hv : Tendsto (volume ∘ s) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 (2 * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have he : (volume ∘ s) = fun r => ENNReal.ofReal (2*r) := by
      funext r
      simp only [Function.comp_apply, s, Real.volume_Ioo]
      congr 1
      ring
    rw [he]
    simpa using ENNReal.tendsto_ofReal ht
  have hwlim : Tendsto (fun r => ∫ t in s r, w t) (𝓝[>] 0) (𝓝 0) :=
    hw.tendsto_setIntegral_nhds_zero hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlim
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    change 0 < r at hr
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    change 0 < r at hr
    have hmul : (∫ t in s r, |f t - f x|) ≤ (2*r) * ∫ t in s r, w t := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (oscillation_integrable hf x r)
        (hw.const_mul (2*r)).integrableOn measurableSet_Ioo
      intro t ht
      change t ∈ Ioo (x-r) (x+r) at ht
      by_cases htx : t = x
      · simp [htx]
      · have hdist : |t - x| ≤ 2*r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hpos : 0 < |t-x| := abs_pos.2 (sub_ne_zero.2 htx)
        calc
          |f t - f x| = |t - x| * w t := by dsimp [w]; field_simp
          _ ≤ 2*r * w t := mul_le_mul_of_nonneg_right hdist (div_nonneg (abs_nonneg _) (abs_nonneg _))
    change (2*r)⁻¹ * (∫ t in s r, |f t - f x|) ≤ _
    simpa [← mul_assoc, hr.ne'] using mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2*r)⁻¹)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_188257.main := by
  intro pulse paste of_cont of_weight
  let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let q : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have ha : StrictAnti a := by
    apply strictAnti_nat_of_succ_lt
    intro n
    change (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n
    rw [pow_succ]
    nlinarith [show 0 < (1 / 2 : ℝ) ^ n by positivity]
  have hap (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha1 : a 0 ≤ 1 := by simp [a]
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hq (n : ℕ) : 1 < q n := by
    dsimp [q]
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have pulses (n : ℕ) := pulse (a (n + 1)) (a n) (a (n + 1) * a n) (q n) n
    (ha (Nat.lt_succ_self n)) (mul_pos (hap _) (hap _)) (hq n)
  choose g l r A hg hpos hs hul hlr hrv hA hflat hmass hlarge using pulses
  have hsum : Summable fun n => (∫ t, g n t) / a (n + 1) := by
    have hgeom : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply hgeom.of_nonneg_of_le
    · intro n
      exact div_nonneg (integral_nonneg (hpos n)) (hap _).le
    · intro n
      exact (div_le_iff₀ (hap _)).2 (by simpa [mul_comm] using hmass n)
  obtain ⟨f, hf, hw, hf0, hfpos, hcont, hfg⟩ := paste a g ha hap ha1 ha0 hg hpos hs hsum
  have bad (p : ℝ) (hp : 1 < p) : ¬ IntegrableOn (fun t => |f t| ^ p) (Icc 0 1) volume := by
    intro hpint
    let M : ℝ := ∫ t in Icc (0 : ℝ) 1, |f t| ^ p
    have hq_lim : Tendsto q atTop (𝓝 1) := by
      simpa [q] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hq_lim.eventually (gt_mem_nhds hp))
    obtain ⟨K, hK⟩ := exists_nat_gt M
    let n := max N K
    have hnM : M < (n : ℝ) := hK.trans_le (by exact_mod_cast le_max_right N K)
    have hnq : q n ≤ p := (hN n (le_max_left N K)).le
    have hsub : Icc (l n) (r n) ⊆ Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨((hap _).trans ((hul n).trans_le ht.1)).le,
        (ht.2.trans (hrv n).le).trans ((ha.antitone (Nat.zero_le n)).trans ha1)⟩
    have lower (t : ℝ) (ht : t ∈ Icc (l n) (r n)) : A n ^ q n ≤ |f t| ^ p := by
      have heq := hfg n t ⟨(hul n).trans_le ht.1, ht.2.trans_lt (hrv n)⟩
      rw [heq, hflat n t ht, abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hA n))]
      exact Real.rpow_le_rpow_of_exponent_le (hA n) hnq
    have hbelow := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
      (measure_Icc_lt_top.ne) lower (hpint.mono_set hsub)
    rw [Real.volume_real_Icc_of_le (hlr n).le] at hbelow
    have habove : (∫ t in Icc (l n) (r n), |f t| ^ p) ≤ M :=
      setIntegral_mono_set hpint (Eventually.of_forall fun t => Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hsub)
    exact (not_lt_of_ge ((hlarge n).trans (hbelow.trans habove))) hnM
  refine ⟨f, hf, ?_, ?_, bad⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      apply of_weight f 0 hf
      simpa only [hf0, sub_zero, abs_of_nonneg (hfpos _)] using hw
    · exact of_cont f x hf (hcont x hx)
  · intro hc
    apply bad 2 (by norm_num)
    exact (hc.abs.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn.integrableOn_compact
      isCompact_Icc

end OMA.R_mo_188257_R1
