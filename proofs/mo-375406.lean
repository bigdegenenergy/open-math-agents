import OMAStatements.S_mo_375406

open OMA.S_mo_375406
open MeasureTheory SchwartzMap Filter
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace Topology ENNReal

namespace OMA.P_mo_375406

noncomputable section

private def chi (R r : ℝ) : ℝ := (max 0 (R - r)) ^ 2

private def chiDeriv (R r : ℝ) : ℝ := -2 * max 0 (R - r)

private lemma continuous_chi (R : ℝ) : Continuous (chi R) := by
  unfold chi
  fun_prop

private lemma continuous_chiDeriv (R : ℝ) : Continuous (chiDeriv R) := by
  unfold chiDeriv
  fun_prop

private lemma chi_nonneg (R r : ℝ) : 0 ≤ chi R r := by
  unfold chi
  positivity

private lemma chi_eq_zero_of_le {R r : ℝ} (h : R ≤ r) : chi R r = 0 := by
  unfold chi
  rw [max_eq_left (by linarith)]
  norm_num

private lemma chiDeriv_eq_zero_of_le {R r : ℝ} (h : R ≤ r) : chiDeriv R r = 0 := by
  unfold chiDeriv
  rw [max_eq_left (by linarith)]
  norm_num

private lemma hasDerivAt_chi (R r : ℝ) : HasDerivAt (chi R) (chiDeriv R r) r := by
  rcases lt_trichotomy r R with hlt | rfl | hgt
  · have h1 : HasDerivAt (fun y : ℝ => (R - y) ^ 2) (chiDeriv R r) r := by
      have hd : HasDerivAt (fun y : ℝ => R - y) (-1) r :=
        ((hasDerivAt_const r R).sub (hasDerivAt_id' r)).congr_deriv (zero_sub 1)
      have hsq := hd.pow 2
      refine hsq.congr_deriv ?_
      unfold chiDeriv
      rw [max_eq_right (by linarith)]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy
    unfold chi
    rw [max_eq_right (by linarith)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h0 : chi r r = 0 := chi_eq_zero_of_le le_rfl
    have h1 : chiDeriv r r = 0 := chiDeriv_eq_zero_of_le le_rfl
    rw [h0, h1]
    simp only [sub_zero, smul_eq_mul, mul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg r (r + h))]
    unfold chi
    have hle : max 0 (r - (r + h)) ≤ |h| := by
      apply max_le (abs_nonneg h)
      have : r - (r + h) = -h := by ring
      rw [this]
      exact neg_le_abs h
    calc (max 0 (r - (r + h))) ^ 2
      _ ≤ |h| ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hle 2
      _ = |h| * |h| := sq |h|
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (chiDeriv R r) r := by
      rw [chiDeriv_eq_zero_of_le hgt.le]
      exact hasDerivAt_const r (0 : ℝ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with y hy
    exact chi_eq_zero_of_le hy.le

private lemma insertNth_add_eq {m : ℕ} (j : Fin (m + 1)) (y : Fin m → ℝ) (r h : ℝ) :
    WithLp.toLp 2 (j.insertNth (r + h) y) =
      WithLp.toLp 2 (j.insertNth r y) + h • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hi : i = j
  · subst hi
    simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [Fin.insertNth_apply_succAbove, hi]

private lemma norm_toLp_insertNth_ge {m : ℕ} (j : Fin (m + 1)) (y : Fin m → ℝ) (r : ℝ) :
    |r| ≤ ‖(WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) r y) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
  have h1 : ‖(WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) r y) : EuclideanSpace ℝ (Fin (m + 1))) j‖ ≤
      ‖(WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) r y) : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
    PiLp.norm_apply_le _ j
  simpa [Fin.insertNth_apply_same, Real.norm_eq_abs] using h1

private lemma integral_partialDeriv_eq_zero {m : ℕ}
    (F G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (j : Fin (m + 1))
    (R : ℝ) (hR : 0 ≤ R)
    (hG_cont : Continuous G)
    (hF_supp : ∀ x, R ≤ ‖x‖ → F x = 0)
    (hG_supp : ∀ x, R ≤ ‖x‖ → G x = 0)
    (hderiv : ∀ x, HasDerivAt (fun h : ℝ => F (x + h • EuclideanSpace.single j 1)) (G x) 0) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)), G x = 0 := by
  have hG_cs : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)
      fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt
        push Not at hlt
        exact hx (hG_supp x hlt.le)
  have hG_int : Integrable G := hG_cont.integrable_of_hasCompactSupport hG_cs
  let e1 := PiLp.volume_preserving_toLp (Fin (m + 1))
  let e2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  have hcomp : MeasurePreserving (WithLp.toLp 2 ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm)
      (volume : Measure (ℝ × (Fin m → ℝ))) (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :=
    e1.comp e2
  have h_eq : (∫ x : EuclideanSpace ℝ (Fin (m + 1)), G x) =
      ∫ p : ℝ × (Fin m → ℝ), G (WithLp.toLp 2 (j.insertNth p.1 p.2)) := by
    rw [← e1.integral_comp (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding G]
    rw [← e2.integral_comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm.measurableEmbedding]
    rfl
  rw [h_eq]
  have hp_int : Integrable (fun p : ℝ × (Fin m → ℝ) => G (WithLp.toLp 2 (j.insertNth p.1 p.2))) := by
    exact hcomp.integrable_comp_of_integrable hG_int
  rw [Measure.volume_eq_prod ℝ (Fin m → ℝ)] at hp_int ⊢
  rw [integral_prod_symm _ hp_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  let H : ℝ → ℝ := fun r => F (WithLp.toLp 2 (j.insertNth r y))
  let H' : ℝ → ℝ := fun r => G (WithLp.toLp 2 (j.insertNth r y))
  have hH_deriv : ∀ r : ℝ, HasDerivAt H (H' r) r := by
    intro r
    have h0 : HasDerivAt (fun h : ℝ => F (WithLp.toLp 2 (j.insertNth r y) + h • EuclideanSpace.single j (1 : ℝ)))
        (H' r) (r - r) := by
      simpa only [sub_self] using hderiv (WithLp.toLp 2 (j.insertNth r y))
    have hcomp' := h0.comp (h := fun s : ℝ => s - r) r ((hasDerivAt_id' r).sub_const r)
    simp only [mul_one] at hcomp'
    refine hcomp'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show H s = F (WithLp.toLp 2 (j.insertNth r y) + (s - r) • EuclideanSpace.single j 1)
    rw [← insertNth_add_eq]
    have : r + (s - r) = s := by ring
    rw [this]
  have hH'_zero : ∀ r : ℝ, r ∉ Set.Ioc (-R) R → H' r = 0 := by
    intro r hr
    apply hG_supp
    have habs : R ≤ |r| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
      rcases hr with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    exact habs.trans (norm_toLp_insertNth_ge j y r)
  have h_ind : H' = (Set.Ioc (-R) R).indicator H' := by
    ext r
    by_cases hr : r ∈ Set.Ioc (-R) R
    · rw [Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr, hH'_zero r hr]
  calc (∫ r : ℝ, H' r)
    _ = ∫ r : ℝ, (Set.Ioc (-R) R).indicator H' r := by rw [← h_ind]
    _ = ∫ r in Set.Ioc (-R) R, H' r := integral_indicator measurableSet_Ioc
    _ = ∫ r in (-R)..R, H' r := (intervalIntegral.integral_of_le (by linarith)).symm
    _ = H R - H (-R) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hH_deriv r) ?_
      have hH'_cont : Continuous H' := by
        refine hG_cont.comp ((PiLp.continuous_toLp 2 _).comp ?_)
        exact continuous_pi fun i => by
          by_cases hi : i = j
          · subst hi; simp [Fin.insertNth_apply_same]; exact continuous_id
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove]; exact continuous_const
      exact hH'_cont.intervalIntegrable (-R) R
    _ = 0 := by
      have h1 : H R = 0 := hF_supp _ (by
        calc R = |R| := (abs_of_nonneg hR).symm
          _ ≤ ‖(WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) R y) : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
            norm_toLp_insertNth_ge j y R)
      have h2 : H (-R) = 0 := hF_supp _ (by
        calc R = |-R| := by rw [abs_neg, abs_of_nonneg hR]
          _ ≤ ‖(WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) (-R) y) : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
            norm_toLp_insertNth_ge j y (-R))
      rw [h1, h2, sub_self]

private lemma hasDerivAt_rho {m : ℕ} (ε : ℝ) (hε : 0 < ε) (j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasDerivAt (fun r : ℝ => Real.sqrt (‖x + r • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 + ε ^ 2))
      (x j / Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) 0 := by
  have hnorm_sq : ∀ r : ℝ, ‖x + r • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * x j * r + r ^ 2 := by
    intro r
    rw [norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_single_right,
      norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have h1 : HasDerivAt (fun r : ℝ => ‖x + r • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 + ε ^ 2)
      (2 * x j) 0 := by
    have hpoly : HasDerivAt (fun r : ℝ => ‖x‖ ^ 2 + 2 * x j * r + r ^ 2 + ε ^ 2) (2 * x j) 0 := by
      have hd := (((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * x j))).add
        ((hasDerivAt_id' (0 : ℝ)).pow 2)).add (hasDerivAt_const (0 : ℝ) (ε ^ 2))
      exact hd.congr_deriv (by simp)
    refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [hnorm_sq r]
  have hpos : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h2 := h1.sqrt (by simpa using hpos)
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp

set_option maxHeartbeats 800000 in
private lemma wave_zero_at_origin {m : ℕ} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (v vt vtt : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (vx vtx vxx : Fin (m + 1) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hvt_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => vt p.1 p.2))
    (hvtt_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => vtt p.1 p.2))
    (hvx_cont : ∀ j, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => vx j p.1 p.2))
    (hvtx_cont : ∀ j, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => vtx j p.1 p.2))
    (hvxx_cont : ∀ j, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => vxx j p.1 p.2))
    (hv_t : ∀ s x, HasDerivAt (fun s' => v s' x) (vt s x) s)
    (hvt_t : ∀ s x, HasDerivAt (fun s' => vt s' x) (vtt s x) s)
    (hvx_t : ∀ j s x, HasDerivAt (fun s' => vx j s' x) (vtx j s x) s)
    (hvt_x : ∀ j s x, HasDerivAt (fun r : ℝ => vt s (x + r • EuclideanSpace.single j (1 : ℝ))) (vtx j s x) 0)
    (hvx_x : ∀ j s x, HasDerivAt (fun r : ℝ => vx j s (x + r • EuclideanSpace.single j (1 : ℝ))) (vxx j s x) 0)
    (hpde : ∀ s x, vtt s x = ∑ j : Fin (m + 1), vxx j s x)
    (hv0 : v 0 0 = 0)
    (hvt0 : ∀ x, ‖x‖ ≤ t + δ → vt 0 x = 0)
    (hvx0 : ∀ j x, vx j 0 x = 0) :
    v t 0 = 0 := by
  let V := EuclideanSpace ℝ (Fin (m + 1))
  let R : ℝ := t + δ
  let ε : ℝ := δ / 2
  have hR_pos : 0 < R := by positivity
  have hε_pos : 0 < ε := by positivity
  let rho : V → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 + ε ^ 2)
  have hrho_cont : Continuous rho := by fun_prop
  have hrho_ge_norm : ∀ x : V, ‖x‖ ≤ rho x := fun x => by
    have : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt this
  have hrho_pos : ∀ x : V, 0 < rho x := fun x => Real.sqrt_pos.mpr (by positivity)
  let w : ℝ → V → ℝ := fun s x => chi R (s + rho x)
  let wt : ℝ → V → ℝ := fun s x => chiDeriv R (s + rho x)
  let wx : Fin (m + 1) → ℝ → V → ℝ := fun j s x => chiDeriv R (s + rho x) * (x j / rho x)
  have hw_cont : Continuous (fun p : ℝ × V => w p.1 p.2) :=
    (continuous_chi R).comp (continuous_fst.add (hrho_cont.comp continuous_snd))
  have hwt_cont : Continuous (fun p : ℝ × V => wt p.1 p.2) :=
    (continuous_chiDeriv R).comp (continuous_fst.add (hrho_cont.comp continuous_snd))
  have hwx_cont : ∀ j, Continuous (fun p : ℝ × V => wx j p.1 p.2) := fun j =>
    hwt_cont.mul (((PiLp.continuous_apply 2 _ j).comp continuous_snd).div
      (hrho_cont.comp continuous_snd) (fun p => (hrho_pos p.2).ne'))
  have hw_zero : ∀ s x, -1 ≤ s → R + 1 ≤ ‖x‖ → w s x = 0 := fun s x hs hx =>
    chi_eq_zero_of_le (by linarith [hrho_ge_norm x])
  have hwt_zero : ∀ s x, -1 ≤ s → R + 1 ≤ ‖x‖ → wt s x = 0 := fun s x hs hx =>
    chiDeriv_eq_zero_of_le (by linarith [hrho_ge_norm x])
  have hwx_zero : ∀ j s x, -1 ≤ s → R + 1 ≤ ‖x‖ → wx j s x = 0 := fun j s x hs hx => by
    change wt s x * (x j / rho x) = 0
    rw [hwt_zero s x hs hx, zero_mul]
  let e : ℝ → V → ℝ := fun s x =>
    w s x * ((vt s x) ^ 2 + ∑ j : Fin (m + 1), (vx j s x) ^ 2)
  let e' : ℝ → V → ℝ := fun s x =>
    wt s x * ((vt s x) ^ 2 + ∑ j : Fin (m + 1), (vx j s x) ^ 2) +
    w s x * (2 * vt s x * vtt s x + ∑ j : Fin (m + 1), 2 * vx j s x * vtx j s x)
  have he_cont : Continuous (fun p : ℝ × V => e p.1 p.2) :=
    hw_cont.mul ((hvt_cont.pow 2).add (continuous_finsetSum _ fun j _ => (hvx_cont j).pow 2))
  have he'_cont : Continuous (fun p : ℝ × V => e' p.1 p.2) :=
    (hwt_cont.mul ((hvt_cont.pow 2).add (continuous_finsetSum _ fun j _ => (hvx_cont j).pow 2))).add
      (hw_cont.mul (((continuous_const.mul hvt_cont).mul hvtt_cont).add
        (continuous_finsetSum _ fun j _ => (continuous_const.mul (hvx_cont j)).mul (hvtx_cont j))))
  have he_deriv : ∀ s x, HasDerivAt (fun s' => e s' x) (e' s x) s := by
    intro s x
    have hw_d : HasDerivAt (fun s' => w s' x) (wt s x) s := by
      have h1 : HasDerivAt (fun s' : ℝ => s' + rho x) 1 s := (hasDerivAt_id' s).add_const (rho x)
      have h2 := (hasDerivAt_chi R (s + rho x)).comp s h1
      exact h2.congr_deriv (mul_one _)
    have hvt_sq : HasDerivAt (fun s' => (vt s' x) ^ 2) (2 * vt s x * vtt s x) s := by
      refine ((hvt_t s x).pow 2).congr_deriv ?_
      simp
    have hvx_sum : HasDerivAt (fun s' => ∑ j : Fin (m + 1), (vx j s' x) ^ 2)
        (∑ j : Fin (m + 1), 2 * vx j s x * vtx j s x) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      refine ((hvx_t j s x).pow 2).congr_deriv ?_
      simp
    have hprod := hw_d.mul (hvt_sq.add hvx_sum)
    refine hprod.congr_deriv ?_
    dsimp only [e', Pi.add_apply]
  -- Compact box bound for differentiation under the integral sign
  let K : Set V := Metric.closedBall 0 (R + 1)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hbox_compact : IsCompact (Set.Icc (-1 : ℝ) (t + 1) ×ˢ K) :=
    isCompact_Icc.prod hK_compact
  obtain ⟨M, hM⟩ := hbox_compact.exists_bound_of_continuousOn he'_cont.continuousOn
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  let bound : V → ℝ := K.indicator (fun _ => max M 0)
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := hK_compact.measure_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  let E : ℝ → ℝ := fun s => ∫ x : V, e s x
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt E (∫ x : V, e' s x) s := by
    intro s hs
    have hIoo : Set.Ioo (-1 : ℝ) (t + 1) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    have he_int : ∀ s', -1 ≤ s' → Integrable (e s') := fun s' hs' => by
      have hcont : Continuous (e s') := he_cont.comp (continuous_const.prodMk continuous_id)
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx => ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hx (by simp only [e, hw_zero s' x hs' hlt.le, zero_mul])
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := e) (F' := e') hIoo
      (Eventually.of_forall fun s' => (he_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (he_int s (by linarith [hs.1]))
      (he'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x s' hs' => by
        dsimp only [bound]
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
          exact (hM (s', x) ⟨⟨hs'.1.le, hs'.2.le⟩, hx⟩).trans (le_max_left M 0)
        · rw [Set.indicator_of_notMem hx]
          have hnorm : R + 1 ≤ ‖x‖ := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
            exact hx.le
          have h0 : e' s' x = 0 := by
            simp only [e', hw_zero s' x hs'.1.le hnorm, hwt_zero s' x hs'.1.le hnorm, zero_mul, add_zero]
          rw [h0, norm_zero])
      hbound_int
      (Eventually.of_forall fun x s' _ => he_deriv s' x)
    exact hres.2
  -- Show E'(s) ≤ 0 for all s ∈ [0, t]
  have hE'_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) t, (∫ x : V, e' s x) ≤ 0 := by
    intro s hs
    have hs_ge : -1 ≤ s := by linarith [hs.1]
    -- Integration by parts for each coordinate j
    have hibp : ∀ j : Fin (m + 1),
        ∫ x : V, (2 * wx j s x * vx j s x * vt s x +
          2 * w s x * vxx j s x * vt s x +
          2 * w s x * vx j s x * vtx j s x) = 0 := by
      intro j
      refine integral_partialDeriv_eq_zero
        (fun x => 2 * w s x * vx j s x * vt s x)
        (fun x => 2 * wx j s x * vx j s x * vt s x +
          2 * w s x * vxx j s x * vt s x +
          2 * w s x * vx j s x * vtx j s x)
        j (R + 1) (by positivity) ?_ ?_ ?_ ?_
      · have h1 : Continuous (fun x => w s x) := hw_cont.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun x => wx j s x) := (hwx_cont j).comp (continuous_const.prodMk continuous_id)
        have h3 : Continuous (fun x => vx j s x) := (hvx_cont j).comp (continuous_const.prodMk continuous_id)
        have h4 : Continuous (fun x => vt s x) := hvt_cont.comp (continuous_const.prodMk continuous_id)
        have h5 : Continuous (fun x => vxx j s x) := (hvxx_cont j).comp (continuous_const.prodMk continuous_id)
        have h6 : Continuous (fun x => vtx j s x) := (hvtx_cont j).comp (continuous_const.prodMk continuous_id)
        fun_prop
      · intro x hx
        simp only [hw_zero s x hs_ge hx, mul_zero, zero_mul]
      · intro x hx
        simp only [hw_zero s x hs_ge hx, hwx_zero j s x hs_ge hx, mul_zero, zero_mul, add_zero]
      · intro x
        have hw_x : HasDerivAt (fun r : ℝ => w s (x + r • EuclideanSpace.single j (1 : ℝ))) (wx j s x) 0 := by
          have h1 := (hasDerivAt_rho ε hε_pos j x).const_add s
          have hchi : HasDerivAt (chi R) (chiDeriv R (s + rho x))
              (s + Real.sqrt (‖x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 + ε ^ 2)) := by
            simpa [rho] using hasDerivAt_chi R (s + rho x)
          exact hchi.comp (0 : ℝ) h1
        have hprod := ((hw_x.const_mul 2).mul (hvx_x j s x)).mul (hvt_x j s x)
        refine hprod.congr_deriv ?_
        simp only [Pi.mul_apply, zero_smul, add_zero]
        ring
    -- Subtract the sum of IBP integrals (= 0) from ∫ e' s
    let g_ibp : Fin (m + 1) → V → ℝ := fun j x =>
      2 * wx j s x * vx j s x * vt s x +
      2 * w s x * vxx j s x * vt s x +
      2 * w s x * vx j s x * vtx j s x
    have hg_int : ∀ j, Integrable (g_ibp j) := fun j => by
      have hcont : Continuous (g_ibp j) := by
        have h1 : Continuous (fun x => w s x) := hw_cont.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun x => wx j s x) := (hwx_cont j).comp (continuous_const.prodMk continuous_id)
        have h3 : Continuous (fun x => vx j s x) := (hvx_cont j).comp (continuous_const.prodMk continuous_id)
        have h4 : Continuous (fun x => vt s x) := hvt_cont.comp (continuous_const.prodMk continuous_id)
        have h5 : Continuous (fun x => vxx j s x) := (hvxx_cont j).comp (continuous_const.prodMk continuous_id)
        have h6 : Continuous (fun x => vtx j s x) := (hvtx_cont j).comp (continuous_const.prodMk continuous_id)
        fun_prop
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx => ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hx (by simp only [g_ibp, hw_zero s x hs_ge hlt.le, hwx_zero j s x hs_ge hlt.le,
        mul_zero, zero_mul, add_zero])
    have hsum_zero : (∫ x : V, ∑ j : Fin (m + 1), g_ibp j x) = 0 := by
      rw [integral_finsetSum _ fun j _ => hg_int j]
      exact Finset.sum_eq_zero fun j _ => hibp j
    have he'_int : Integrable (e' s) := by
      have hcont : Continuous (e' s) := he'_cont.comp (continuous_const.prodMk continuous_id)
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx => ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hx (by simp only [e', hw_zero s x hs_ge hlt.le, hwt_zero s x hs_ge hlt.le, zero_mul, add_zero])
    have hsub : (∫ x : V, e' s x) = ∫ x : V, (e' s x - ∑ j : Fin (m + 1), g_ibp j x) := by
      rw [integral_sub he'_int (integrable_finsetSum _ fun j _ => hg_int j), hsum_zero, sub_zero]
    rw [hsub]
    suffices h : 0 ≤ -(∫ x : V, (e' s x - ∑ j : Fin (m + 1), g_ibp j x)) by linarith
    rw [← integral_neg]
    refine integral_nonneg fun x => neg_nonneg.mpr ?_
    -- Pointwise nonpositivity via completing the square!
    have hcancel : e' s x - ∑ j : Fin (m + 1), g_ibp j x =
        wt s x * ((vt s x) ^ 2 + ∑ j : Fin (m + 1), (vx j s x) ^ 2) -
        ∑ j : Fin (m + 1), 2 * wx j s x * vx j s x * vt s x := by
      simp only [e', g_ibp, hpde s x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : ∀ j : Fin (m + 1), w s x * (2 * vt s x * vxx j s x) = 2 * w s x * vxx j s x * vt s x :=
        fun j => by ring
      have h2 : ∀ j : Fin (m + 1), w s x * (2 * vx j s x * vtx j s x) = 2 * w s x * vx j s x * vtx j s x :=
        fun j => by ring
      simp_rw [h1, h2]
      ring
    rw [hcancel]
    let c : ℝ := 2 * max 0 (R - (s + rho x))
    have hc : 0 ≤ c := by positivity
    have hwt_eq : wt s x = -c := by simp only [wt, chiDeriv, c]; ring
    have hwx_eq : ∀ j, wx j s x = -c * (x j / rho x) := fun j => by
      simp only [wx, chiDeriv, c]; ring
    rw [hwt_eq]
    simp_rw [hwx_eq]
    have hquad : 0 ≤ (vt s x) ^ 2 + ∑ j : Fin (m + 1), (vx j s x) ^ 2 -
        ∑ j : Fin (m + 1), 2 * (x j / rho x) * vx j s x * vt s x := by
      have hsq_sum : ∑ j : Fin (m + 1), (vx j s x - (x j / rho x) * vt s x) ^ 2 =
          ∑ j : Fin (m + 1), (vx j s x) ^ 2 -
          ∑ j : Fin (m + 1), 2 * (x j / rho x) * vx j s x * vt s x +
          ((∑ j : Fin (m + 1), (x j) ^ 2) / (rho x) ^ 2) * (vt s x) ^ 2 := by
        have hexp : ∀ j : Fin (m + 1), (vx j s x - (x j / rho x) * vt s x) ^ 2 =
            (vx j s x) ^ 2 - 2 * (x j / rho x) * vx j s x * vt s x +
            ((x j) ^ 2 / (rho x) ^ 2) * (vt s x) ^ 2 := fun j => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      have hnorm_eq : ∑ j : Fin (m + 1), (x j) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        congr 1; ext j; rw [Real.norm_eq_abs, sq_abs]
      have hfrac : (∑ j : Fin (m + 1), (x j) ^ 2) / (rho x) ^ 2 ≤ 1 := by
        rw [hnorm_eq, div_le_one (sq_pos_of_pos (hrho_pos x))]
        rw [Real.sq_sqrt (by positivity)]
        linarith [sq_nonneg ε]
      have hterm1 : 0 ≤ (1 - (∑ j : Fin (m + 1), (x j) ^ 2) / (rho x) ^ 2) * (vt s x) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hterm2 : 0 ≤ ∑ j : Fin (m + 1), (vx j s x - (x j / rho x) * vt s x) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    have hfactor : -c * ((vt s x) ^ 2 + ∑ j : Fin (m + 1), (vx j s x) ^ 2) -
        ∑ j : Fin (m + 1), 2 * (-c * (x j / rho x)) * vx j s x * vt s x =
        -c * ((vt s x) ^ 2 + ∑ j : Fin (m + 1), (vx j s x) ^ 2 -
          ∑ j : Fin (m + 1), 2 * (x j / rho x) * vx j s x * vt s x) := by
      have h1 : ∀ j : Fin (m + 1), 2 * (-c * (x j / rho x)) * vx j s x * vt s x =
          -c * (2 * (x j / rho x) * vx j s x * vt s x) := fun j => by ring
      simp_rw [h1, ← Finset.mul_sum]
      ring
    rw [hfactor]
    nlinarith
  -- E is antitone on [0, t]
  have hE_anti : AntitoneOn E (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun s hs => (hE_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hE_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hE_deriv s (interior_subset hs)).deriv]
      exact hE'_nonpos s (interior_subset hs)
  -- E(0) = 0
  have hE0 : E 0 = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp only [e, hvx0, sq, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hx : ‖x‖ ≤ t + δ
    · simp [hvt0 x hx]
    · push Not at hx
      have hw0 : w 0 x = 0 := chi_eq_zero_of_le (by linarith [hrho_ge_norm x])
      simp [hw0]
  -- Hence vt(s, 0) = 0 for all s ∈ [0, t]
  have hvt_zero_origin : ∀ s ∈ Set.Icc (0 : ℝ) t, vt s 0 = 0 := by
    intro s hs
    have hEs_le : E s ≤ 0 := by
      calc E s ≤ E 0 := hE_anti ⟨le_rfl, ht.le⟩ hs hs.1
        _ = 0 := hE0
    have he_nonneg : ∀ x : V, 0 ≤ e s x := fun x =>
      mul_nonneg (chi_nonneg R (s + rho x))
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
    have hEs_ge : 0 ≤ E s := integral_nonneg he_nonneg
    have hEs_eq : E s = 0 := le_antisymm hEs_le hEs_ge
    have he_cont_s : Continuous (e s) := he_cont.comp (continuous_const.prodMk continuous_id)
    have he_int_s : Integrable (e s) := by
      refine he_cont_s.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx => ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hx (by simp only [e, hw_zero s x (by linarith [hs.1]) hlt.le, zero_mul])
    have hae : e s =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg he_nonneg he_int_s).mp hEs_eq
    have heq : e s = 0 := (Continuous.ae_eq_iff_eq volume he_cont_s continuous_const).mp hae
    have h0 : e s 0 = 0 := congr_fun heq 0
    have hw_pos : 0 < w s 0 := by
      have hrho0 : rho 0 = ε := by simp [rho, Real.sqrt_sq hε_pos.le]
      have hlt : s + rho 0 < R := by
        rw [hrho0]
        dsimp only [R, ε]
        linarith [hs.2]
      unfold w chi
      rw [max_eq_right (by linarith)]
      positivity
    have hsum0 : (vt s 0) ^ 2 + ∑ j : Fin (m + 1), (vx j s 0) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hw_pos.ne'
    have hsq0 : (vt s 0) ^ 2 = 0 := by
      have h1 : 0 ≤ (vt s 0) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ∑ j : Fin (m + 1), (vx j s 0) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    exact sq_eq_zero_iff.mp hsq0
  -- Finally, v(t, 0) = v(0, 0) = 0 by FTC
  have hconst : v t 0 - v 0 0 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => v s 0) (f' := fun s => vt s 0) (a := 0) (b := t)
      (fun s _ => hv_t s 0)
      ((hvt_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t)
    rw [← hftc]
    trans (∫ _ in (0 : ℝ)..t, (0 : ℝ))
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      exact hvt_zero_origin s hs
    · exact intervalIntegral.integral_zero
  linarith

-- Kernel functions for the Fourier representation
private def k0 (s : ℝ) {V : Type*} [NormedAddCommGroup V] (ξ : V) : ℝ :=
  s * Real.sinc (s * (2 * Real.pi * ‖ξ‖))

private def k1 (s : ℝ) {V : Type*} [NormedAddCommGroup V] (ξ : V) : ℝ :=
  Real.cos (s * (2 * Real.pi * ‖ξ‖))

private def k2 (s : ℝ) {V : Type*} [NormedAddCommGroup V] (ξ : V) : ℝ :=
  -(2 * Real.pi * ‖ξ‖) ^ 2 * k0 s ξ

private lemma k0_eq_sin_div {V : Type*} [NormedAddCommGroup V] (s : ℝ) (ξ : V) (hξ : ‖ξ‖ ≠ 0) :
    k0 s ξ = Real.sin (s * (2 * Real.pi * ‖ξ‖)) / (2 * Real.pi * ‖ξ‖) := by
  unfold k0
  by_cases hs : s = 0
  · simp [hs]
  · have ha : 2 * Real.pi * ‖ξ‖ ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero (mul_ne_zero hs ha)]
    field_simp

private lemma hasDerivAt_k0 {V : Type*} [NormedAddCommGroup V] (s : ℝ) (ξ : V) :
    HasDerivAt (fun s' => k0 s' ξ) (k1 s ξ) s := by
  by_cases hξ : ‖ξ‖ = 0
  · have h1 : (fun s' => k0 s' ξ) = id := by
      ext s'; simp [k0, hξ]
    rw [h1]
    simp only [k1, hξ, mul_zero, Real.cos_zero]
    exact hasDerivAt_id s
  · have h1 : (fun s' => k0 s' ξ) = fun s' => Real.sin (s' * (2 * Real.pi * ‖ξ‖)) / (2 * Real.pi * ‖ξ‖) := by
      ext s'; exact k0_eq_sin_div s' ξ hξ
    rw [h1]
    have ha : 2 * Real.pi * ‖ξ‖ ≠ 0 := by positivity
    have hd := (((hasDerivAt_id' s).mul_const (2 * Real.pi * ‖ξ‖)).sin).div_const (2 * Real.pi * ‖ξ‖)
    have heq : Real.cos (s * (2 * Real.pi * ‖ξ‖)) * (1 * (2 * Real.pi * ‖ξ‖)) / (2 * Real.pi * ‖ξ‖) = k1 s ξ := by
      unfold k1; field_simp
    rwa [heq] at hd

private lemma hasDerivAt_k1 {V : Type*} [NormedAddCommGroup V] (s : ℝ) (ξ : V) :
    HasDerivAt (fun s' => k1 s' ξ) (k2 s ξ) s := by
  by_cases hξ : ‖ξ‖ = 0
  · have h1 : (fun s' => k1 s' ξ) = fun _ => 1 := by
      ext s'; simp [k1, hξ]
    rw [h1]
    simp only [k2, hξ, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul]
    exact hasDerivAt_const s (1 : ℝ)
  · have ha : 2 * Real.pi * ‖ξ‖ ≠ 0 := by positivity
    have hd := ((hasDerivAt_id' s).mul_const (2 * Real.pi * ‖ξ‖)).cos
    have heq : -Real.sin (s * (2 * Real.pi * ‖ξ‖)) * (1 * (2 * Real.pi * ‖ξ‖)) = k2 s ξ := by
      rw [k2, k0_eq_sin_div s ξ hξ]; field_simp
    rwa [heq] at hd

private lemma abs_k0_le {V : Type*} [NormedAddCommGroup V] (s : ℝ) (ξ : V) :
    |k0 s ξ| ≤ |s| := by
  unfold k0
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sinc_le_one _)

private lemma abs_k1_le {V : Type*} [NormedAddCommGroup V] (s : ℝ) (ξ : V) :
    |k1 s ξ| ≤ 1 := Real.abs_cos_le_one _

private lemma abs_k2_le {V : Type*} [NormedAddCommGroup V] (s : ℝ) (ξ : V) :
    |k2 s ξ| ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * |s| := by
  unfold k2
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_k0_le s ξ) (sq_nonneg _)

private lemma integrable_poly_mul_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (h : 𝓢(V, ℂ)) (C : ℝ) :
    Integrable (fun ξ : V => C * (1 + ‖ξ‖) ^ 3 * ‖h ξ‖) := by
  have h0 : Integrable (fun ξ : V => ‖h ξ‖) := by simpa using h.integrable_pow_mul volume 0
  have h1 : Integrable (fun ξ : V => ‖ξ‖ * ‖h ξ‖) := by simpa using h.integrable_pow_mul volume 1
  have h2 : Integrable (fun ξ : V => ‖ξ‖ ^ 2 * ‖h ξ‖) := by simpa using h.integrable_pow_mul volume 2
  have h3 : Integrable (fun ξ : V => ‖ξ‖ ^ 3 * ‖h ξ‖) := by simpa using h.integrable_pow_mul volume 3
  have hsum : Integrable (fun ξ : V => C * (‖h ξ‖ + 3 * (‖ξ‖ * ‖h ξ‖) + 3 * (‖ξ‖ ^ 2 * ‖h ξ‖) + ‖ξ‖ ^ 3 * ‖h ξ‖)) :=
    (((h0.add (h1.const_mul 3)).add (h2.const_mul 3)).add h3).const_mul C
  refine hsum.congr (Eventually.of_forall fun ξ => ?_)
  ring

set_option maxHeartbeats 2400000 in
private lemma integral_sinc_fourierInv_eq_zero {m : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hg : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖x‖ ≤ t + δ → g x = 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      ((t * Real.sinc (t * (2 * Real.pi * ‖ξ‖)) : ℝ) : ℂ) * (𝓕⁻ g) ξ = 0 := by
  let V := EuclideanSpace ℝ (Fin (m + 1))
  let h : 𝓢(V, ℂ) := 𝓕⁻ g
  let phase : V → V → ℂ := fun ξ x => Complex.exp (↑(-2 * Real.pi * inner ℝ ξ x) * Complex.I)
  have hphase_norm : ∀ ξ x, ‖phase ξ x‖ = 1 := fun ξ x =>
    Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * inner ℝ ξ x)
  have hphase_cont : Continuous (fun p : (ℝ × V) × V => phase p.2 p.1.2) := by
    unfold phase; fun_prop
  have hphase_cont_x : ∀ x : V, Continuous (fun ξ : V => phase ξ x) := fun x => by
    unfold phase; fun_prop
  have hphase_deriv : ∀ (j : Fin (m + 1)) (ξ x : V),
      HasDerivAt (fun r : ℝ => phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)))
        ((-((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * phase ξ x) 0 := by
    intro j ξ x
    have hlin : ∀ r : ℝ, -2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ)) =
        -2 * Real.pi * inner ℝ ξ x + (-2 * Real.pi * ξ j) * r := by
      intro r
      rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [conj_trivial]
      ring
    have hd1 : HasDerivAt (fun r : ℝ => (↑(-2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ))) : ℂ) * Complex.I)
        ((↑(-2 * Real.pi * ξ j) : ℂ) * Complex.I) 0 := by
      have hreal : HasDerivAt (fun r : ℝ => -2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ)))
          (-2 * Real.pi * ξ j) 0 := by
        have hp : HasDerivAt (fun r : ℝ => -2 * Real.pi * inner ℝ ξ x + (-2 * Real.pi * ξ j) * r)
            (-2 * Real.pi * ξ j) 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi * ξ j)).const_add (-2 * Real.pi * inner ℝ ξ x)
          simpa only [mul_one] using this
        exact hp.congr_of_eventuallyEq (Eventually.of_forall hlin)
      exact (hreal.ofReal_comp).mul_const Complex.I
    have hexp := hd1.cexp
    convert hexp using 1
    simp only [phase, zero_smul, add_zero]
    push_cast
    ring
  -- Define the 6 Fourier integrals
  let factor : Fin (m + 1) → V → ℂ := fun j ξ => -((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I
  have hfactor_norm : ∀ j ξ, ‖factor j ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := fun j ξ => by
    simp only [factor, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j) (by positivity)
  let u : ℝ → V → ℂ := fun s x => ∫ ξ : V, (k0 s ξ : ℂ) * h ξ * phase ξ x
  let ut : ℝ → V → ℂ := fun s x => ∫ ξ : V, (k1 s ξ : ℂ) * h ξ * phase ξ x
  let utt : ℝ → V → ℂ := fun s x => ∫ ξ : V, (k2 s ξ : ℂ) * h ξ * phase ξ x
  let ux : Fin (m + 1) → ℝ → V → ℂ := fun j s x => ∫ ξ : V, (k0 s ξ : ℂ) * factor j ξ * h ξ * phase ξ x
  let utx : Fin (m + 1) → ℝ → V → ℂ := fun j s x => ∫ ξ : V, (k1 s ξ : ℂ) * factor j ξ * h ξ * phase ξ x
  let uxx : Fin (m + 1) → ℝ → V → ℂ := fun j s x => ∫ ξ : V, (k0 s ξ : ℂ) * (factor j ξ) ^ 2 * h ξ * phase ξ x
  -- Common polynomial bound helpers
  have h1_le : ∀ ξ : V, 1 ≤ (1 + ‖ξ‖) ^ 3 := fun ξ =>
    one_le_pow₀ (by linarith [norm_nonneg ξ])
  have hnorm_le : ∀ ξ : V, ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 3 := fun ξ =>
    calc ‖ξ‖ ≤ 1 + ‖ξ‖ := by linarith
      _ ≤ (1 + ‖ξ‖) ^ 3 := le_self_pow₀ (by linarith [norm_nonneg ξ]) (by norm_num)
  have hnorm_sq_le : ∀ ξ : V, ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 3 := fun ξ =>
    calc ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) 2
      _ ≤ (1 + ‖ξ‖) ^ 3 := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (by norm_num)
  have hnorm_cube_le : ∀ ξ : V, ‖ξ‖ ^ 3 ≤ (1 + ‖ξ‖) ^ 3 := fun ξ =>
    pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) 3
  have hk0_cont : Continuous (fun p : ℝ × V => k0 p.1 p.2) := by
    unfold k0
    exact continuous_fst.mul (Real.continuous_sinc.comp (continuous_fst.mul (continuous_const.mul continuous_snd.norm)))
  have hk1_cont : Continuous (fun p : ℝ × V => k1 p.1 p.2) := by
    unfold k1
    exact Real.continuous_cos.comp (continuous_fst.mul (continuous_const.mul continuous_snd.norm))
  have hk2_cont : Continuous (fun p : ℝ × V => k2 p.1 p.2) := by
    unfold k2
    exact (continuous_const.mul continuous_snd.norm).pow 2 |>.neg.mul hk0_cont
  -- Helper: continuity of ∫ ξ, F (s, x) ξ via continuous_of_dominated on bounded |s| < S
  have hcont_of_poly : ∀ (F : (ℝ × V) → V → ℂ)
      (hF_cont : Continuous (fun p : (ℝ × V) × V => F p.1 p.2))
      (hF_bound : ∀ S : ℝ, 0 < S → ∃ C : ℝ, ∀ s x ξ, |s| ≤ S → ‖F (s, x) ξ‖ ≤ C * (1 + ‖ξ‖) ^ 3 * ‖h ξ‖),
      Continuous (fun p : ℝ × V => ∫ ξ : V, F p ξ) := by
    intro F hF_cont hF_bound
    rw [continuous_iff_continuousAt]
    intro p₀
    let S : ℝ := |p₀.1| + 1
    obtain ⟨C, hC⟩ := hF_bound S (by positivity)
    have hball : Metric.ball p₀ 1 ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ zero_lt_one
    refine continuousAt_of_dominated (bound := fun ξ => C * (1 + ‖ξ‖) ^ 3 * ‖h ξ‖) ?_ ?_
      (integrable_poly_mul_norm h C) ?_
    · exact Eventually.of_forall fun p =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hball] with p hp
      refine Eventually.of_forall fun ξ => hC p.1 p.2 ξ ?_
      have hdist : |p.1 - p₀.1| < 1 := by
        have h1 : dist p.1 p₀.1 ≤ dist p p₀ := le_max_left _ _
        rw [Metric.mem_ball] at hp
        rw [← Real.dist_eq]
        linarith
      have : |p.1| ≤ |p.1 - p₀.1| + |p₀.1| := by
        have := abs_add_le (p.1 - p₀.1) p₀.1
        simpa using this
      linarith
    · exact Eventually.of_forall fun ξ =>
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  -- Continuity of ut, utt, ux, utx, uxx
  have hut_cont : Continuous (fun p : ℝ × V => ut p.1 p.2) := by
    refine hcont_of_poly (fun p ξ => (k1 p.1 ξ : ℂ) * h ξ * phase ξ p.2) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_fst.fst.prodMk continuous_snd))).mul
        (h.continuous.comp continuous_snd)).mul hphase_cont
    · intro S _
      refine ⟨1, fun s x ξ _ => ?_⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one, one_mul]
      calc |k1 s ξ| * ‖h ξ‖ ≤ 1 * ‖h ξ‖ := mul_le_mul_of_nonneg_right (abs_k1_le s ξ) (norm_nonneg _)
        _ ≤ (1 + ‖ξ‖) ^ 3 * ‖h ξ‖ := mul_le_mul_of_nonneg_right (h1_le ξ) (norm_nonneg _)
  have hutt_cont : Continuous (fun p : ℝ × V => utt p.1 p.2) := by
    refine hcont_of_poly (fun p ξ => (k2 p.1 ξ : ℂ) * h ξ * phase ξ p.2) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (hk2_cont.comp (continuous_fst.fst.prodMk continuous_snd))).mul
        (h.continuous.comp continuous_snd)).mul hphase_cont
    · intro S hS
      refine ⟨(2 * Real.pi) ^ 2 * S, fun s x ξ hs => ?_⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
      have h1 : |k2 s ξ| ≤ (2 * Real.pi) ^ 2 * S * (1 + ‖ξ‖) ^ 3 := by
        calc |k2 s ξ| ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * |s| := abs_k2_le s ξ
          _ = (2 * Real.pi) ^ 2 * |s| * ‖ξ‖ ^ 2 := by ring
          _ ≤ (2 * Real.pi) ^ 2 * S * (1 + ‖ξ‖) ^ 3 := by
            gcongr
            exact hnorm_sq_le ξ
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hux_cont : ∀ j, Continuous (fun p : ℝ × V => ux j p.1 p.2) := fun j => by
    refine hcont_of_poly (fun p ξ => (k0 p.1 ξ : ℂ) * factor j ξ * h ξ * phase ξ p.2) ?_ ?_
    · have hf : Continuous (fun p : (ℝ × V) × V => factor j p.2) := by
        unfold factor
        exact ((Complex.continuous_ofReal.comp (continuous_const.mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd))).neg).mul continuous_const
      exact (((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_fst.fst.prodMk continuous_snd))).mul hf).mul
        (h.continuous.comp continuous_snd)).mul hphase_cont
    · intro S hS
      refine ⟨2 * Real.pi * S, fun s x ξ hs => ?_⟩
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
      have h1 : |k0 s ξ| * ‖factor j ξ‖ ≤ 2 * Real.pi * S * (1 + ‖ξ‖) ^ 3 := by
        calc |k0 s ξ| * ‖factor j ξ‖ ≤ |s| * (2 * Real.pi * ‖ξ‖) :=
              mul_le_mul (abs_k0_le s ξ) (hfactor_norm j ξ) (norm_nonneg _) (abs_nonneg _)
          _ = 2 * Real.pi * |s| * ‖ξ‖ := by ring
          _ ≤ 2 * Real.pi * S * (1 + ‖ξ‖) ^ 3 := by gcongr; exact hnorm_le ξ
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hutx_cont : ∀ j, Continuous (fun p : ℝ × V => utx j p.1 p.2) := fun j => by
    refine hcont_of_poly (fun p ξ => (k1 p.1 ξ : ℂ) * factor j ξ * h ξ * phase ξ p.2) ?_ ?_
    · have hf : Continuous (fun p : (ℝ × V) × V => factor j p.2) := by
        unfold factor
        exact ((Complex.continuous_ofReal.comp (continuous_const.mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd))).neg).mul continuous_const
      exact (((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_fst.fst.prodMk continuous_snd))).mul hf).mul
        (h.continuous.comp continuous_snd)).mul hphase_cont
    · intro S _
      refine ⟨2 * Real.pi, fun s x ξ _ => ?_⟩
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
      have h1 : |k1 s ξ| * ‖factor j ξ‖ ≤ 2 * Real.pi * (1 + ‖ξ‖) ^ 3 := by
        calc |k1 s ξ| * ‖factor j ξ‖ ≤ 1 * (2 * Real.pi * ‖ξ‖) :=
              mul_le_mul (abs_k1_le s ξ) (hfactor_norm j ξ) (norm_nonneg _) zero_le_one
          _ = 2 * Real.pi * ‖ξ‖ := by ring
          _ ≤ 2 * Real.pi * (1 + ‖ξ‖) ^ 3 := by gcongr; exact hnorm_le ξ
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have huxx_cont : ∀ j, Continuous (fun p : ℝ × V => uxx j p.1 p.2) := fun j => by
    refine hcont_of_poly (fun p ξ => (k0 p.1 ξ : ℂ) * (factor j ξ) ^ 2 * h ξ * phase ξ p.2) ?_ ?_
    · have hf : Continuous (fun p : (ℝ × V) × V => (factor j p.2) ^ 2) := by
        unfold factor
        exact (((Complex.continuous_ofReal.comp (continuous_const.mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd))).neg).mul continuous_const).pow 2
      exact (((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_fst.fst.prodMk continuous_snd))).mul hf).mul
        (h.continuous.comp continuous_snd)).mul hphase_cont
    · intro S hS
      refine ⟨(2 * Real.pi) ^ 2 * S, fun s x ξ hs => ?_⟩
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hphase_norm, mul_one]
      have h1 : |k0 s ξ| * ‖factor j ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * S * (1 + ‖ξ‖) ^ 3 := by
        calc |k0 s ξ| * ‖factor j ξ‖ ^ 2 ≤ |s| * (2 * Real.pi * ‖ξ‖) ^ 2 :=
              mul_le_mul (abs_k0_le s ξ) (pow_le_pow_left₀ (norm_nonneg _) (hfactor_norm j ξ) 2)
                (sq_nonneg _) (abs_nonneg _)
          _ = (2 * Real.pi) ^ 2 * |s| * ‖ξ‖ ^ 2 := by ring
          _ ≤ (2 * Real.pi) ^ 2 * S * (1 + ‖ξ‖) ^ 3 := by gcongr; exact hnorm_sq_le ξ
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  -- Helper for integrability of integrands
  have hint_of_bound : ∀ (F : V → ℂ) (C : ℝ), Continuous F →
      (∀ ξ, ‖F ξ‖ ≤ C * (1 + ‖ξ‖) ^ 3 * ‖h ξ‖) → Integrable F := fun F C hFc hFb =>
    (integrable_poly_mul_norm h C).mono' hFc.aestronglyMeasurable (Eventually.of_forall hFb)
  -- Derivative relations for u, ut, ux
  have hu_t : ∀ s x, HasDerivAt (fun s' => u s' x) (ut s x) s := by
    intro s x
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s' ξ => (k0 s' ξ : ℂ) * h ξ * phase ξ x)
      (F' := fun s' ξ => (k1 s' ξ : ℂ) * h ξ * phase ξ x)
      (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun s' =>
        (((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
          (hphase_cont_x x)).aestronglyMeasurable)
      (hint_of_bound _ (|s| + 1)
        (((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
          (hphase_cont_x x))
        fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
          have : |k0 s ξ| ≤ (|s| + 1) * (1 + ‖ξ‖) ^ 3 :=
            (abs_k0_le s ξ).trans (le_mul_of_one_le_right (by positivity) (h1_le ξ) |>.trans' (by linarith))
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
      (((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
        (hphase_cont_x x)).aestronglyMeasurable
      (Eventually.of_forall fun ξ s' _ => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one, one_mul]
        exact mul_le_mul_of_nonneg_right ((abs_k1_le s' ξ).trans (h1_le ξ)) (norm_nonneg _))
      (integrable_poly_mul_norm h 1)
      (Eventually.of_forall fun ξ s' _ =>
        (((hasDerivAt_k0 s' ξ).ofReal_comp).mul_const (h ξ)).mul_const (phase ξ x))).2
  have hut_t : ∀ s x, HasDerivAt (fun s' => ut s' x) (utt s x) s := by
    intro s x
    let S : ℝ := |s| + 1
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s' ξ => (k1 s' ξ : ℂ) * h ξ * phase ξ x)
      (F' := fun s' ξ => (k2 s' ξ : ℂ) * h ξ * phase ξ x)
      (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun s' =>
        (((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
          (hphase_cont_x x)).aestronglyMeasurable)
      (hint_of_bound _ 1
        (((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
          (hphase_cont_x x))
        fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one, one_mul]
          exact mul_le_mul_of_nonneg_right ((abs_k1_le s ξ).trans (h1_le ξ)) (norm_nonneg _))
      (((Complex.continuous_ofReal.comp (hk2_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
        (hphase_cont_x x)).aestronglyMeasurable
      (Eventually.of_forall fun ξ s' hs' => by
        rw [Metric.mem_ball, Real.dist_eq] at hs'
        have hs'_le : |s'| ≤ S := by
          have := abs_add_le (s' - s) s
          have : |s'| ≤ |s' - s| + |s| := by simpa using this
          linarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
        have h1 : |k2 s' ξ| ≤ (2 * Real.pi) ^ 2 * S * (1 + ‖ξ‖) ^ 3 := by
          calc |k2 s' ξ| ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * |s'| := abs_k2_le s' ξ
            _ = (2 * Real.pi) ^ 2 * |s'| * ‖ξ‖ ^ 2 := by ring
            _ ≤ (2 * Real.pi) ^ 2 * S * (1 + ‖ξ‖) ^ 3 := by gcongr; exact hnorm_sq_le ξ
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (integrable_poly_mul_norm h ((2 * Real.pi) ^ 2 * S))
      (Eventually.of_forall fun ξ s' _ =>
        (((hasDerivAt_k1 s' ξ).ofReal_comp).mul_const (h ξ)).mul_const (phase ξ x))).2
  have hux_t : ∀ j s x, HasDerivAt (fun s' => ux j s' x) (utx j s x) s := by
    intro j s x
    have hf_cont : Continuous (factor j) := by
      unfold factor
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).neg).mul
        continuous_const
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s' ξ => (k0 s' ξ : ℂ) * factor j ξ * h ξ * phase ξ x)
      (F' := fun s' ξ => (k1 s' ξ : ℂ) * factor j ξ * h ξ * phase ξ x)
      (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun s' =>
        ((((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul hf_cont).mul
          h.continuous).mul (hphase_cont_x x)).aestronglyMeasurable)
      (hint_of_bound (fun ξ => (k0 s ξ : ℂ) * factor j ξ * h ξ * phase ξ x) (2 * Real.pi * (|s| + 1))
        ((((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul hf_cont).mul
          h.continuous).mul (hphase_cont_x x))
        fun ξ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
          have h1 : |k0 s ξ| * ‖factor j ξ‖ ≤ 2 * Real.pi * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by
            calc |k0 s ξ| * ‖factor j ξ‖ ≤ |s| * (2 * Real.pi * ‖ξ‖) :=
                  mul_le_mul (abs_k0_le s ξ) (hfactor_norm j ξ) (norm_nonneg _) (abs_nonneg _)
              _ = 2 * Real.pi * |s| * ‖ξ‖ := by ring
              _ ≤ 2 * Real.pi * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by gcongr; linarith; exact hnorm_le ξ
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      ((((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul hf_cont).mul
        h.continuous).mul (hphase_cont_x x)).aestronglyMeasurable
      (Eventually.of_forall fun ξ s' _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
        have h1 : |k1 s' ξ| * ‖factor j ξ‖ ≤ 2 * Real.pi * (1 + ‖ξ‖) ^ 3 := by
          calc |k1 s' ξ| * ‖factor j ξ‖ ≤ 1 * (2 * Real.pi * ‖ξ‖) :=
                mul_le_mul (abs_k1_le s' ξ) (hfactor_norm j ξ) (norm_nonneg _) zero_le_one
            _ = 2 * Real.pi * ‖ξ‖ := by ring
            _ ≤ 2 * Real.pi * (1 + ‖ξ‖) ^ 3 := by gcongr; exact hnorm_le ξ
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (integrable_poly_mul_norm h (2 * Real.pi))
      (Eventually.of_forall fun ξ s' _ =>
        ((((hasDerivAt_k0 s' ξ).ofReal_comp).mul_const (factor j ξ)).mul_const (h ξ)).mul_const (phase ξ x))).2
  have hut_x : ∀ j s x, HasDerivAt (fun r : ℝ => ut s (x + r • EuclideanSpace.single j (1 : ℝ))) (utx j s x) 0 := by
    intro j s x
    have hf_cont : Continuous (factor j) := by
      unfold factor
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).neg).mul
        continuous_const
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (r : ℝ) ξ => (k1 s ξ : ℂ) * h ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)))
      (F' := fun (r : ℝ) ξ => (k1 s ξ : ℂ) * factor j ξ * h ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)))
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun r =>
        (((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
          (hphase_cont_x _)).aestronglyMeasurable)
      (hint_of_bound (fun ξ => (k1 s ξ : ℂ) * h ξ * phase ξ (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))) 1
        (((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul h.continuous).mul
          (hphase_cont_x _))
        fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one, one_mul]
          exact mul_le_mul_of_nonneg_right ((abs_k1_le s ξ).trans (h1_le ξ)) (norm_nonneg _))
      ((((Complex.continuous_ofReal.comp (hk1_cont.comp (continuous_const.prodMk continuous_id))).mul hf_cont).mul
        h.continuous).mul (hphase_cont_x _)).aestronglyMeasurable
      (Eventually.of_forall fun ξ r _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
        have h1 : |k1 s ξ| * ‖factor j ξ‖ ≤ 2 * Real.pi * (1 + ‖ξ‖) ^ 3 := by
          calc |k1 s ξ| * ‖factor j ξ‖ ≤ 1 * (2 * Real.pi * ‖ξ‖) :=
                mul_le_mul (abs_k1_le s ξ) (hfactor_norm j ξ) (norm_nonneg _) zero_le_one
            _ = 2 * Real.pi * ‖ξ‖ := by ring
            _ ≤ 2 * Real.pi * (1 + ‖ξ‖) ^ 3 := by gcongr; exact hnorm_le ξ
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (integrable_poly_mul_norm h (2 * Real.pi))
      (Eventually.of_forall fun ξ r _ => by
        have hshift : HasDerivAt (fun r' : ℝ => phase ξ (x + r' • EuclideanSpace.single j (1 : ℝ)))
            (factor j ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ))) r := by
          have hd0 : HasDerivAt (fun r' : ℝ => phase ξ (x + r • EuclideanSpace.single j (1 : ℝ) + r' • EuclideanSpace.single j (1 : ℝ)))
              (factor j ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ))) (r - r) := by
            simpa only [sub_self] using hphase_deriv j ξ (x + r • EuclideanSpace.single j (1 : ℝ))
          have hcomp := hd0.scomp (h := fun r' : ℝ => r' - r) r ((hasDerivAt_id' r).sub_const r)
          simp only [one_smul] at hcomp
          refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r' => ?_)
          show phase ξ (x + r' • EuclideanSpace.single j (1 : ℝ)) =
            phase ξ (x + r • EuclideanSpace.single j (1 : ℝ) + (r' - r) • EuclideanSpace.single j (1 : ℝ))
          rw [add_assoc, ← add_smul, add_sub_cancel]
        have hmul := hshift.const_mul ((k1 s ξ : ℂ) * h ξ)
        have heq : (k1 s ξ : ℂ) * h ξ * (factor j ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ))) =
            (k1 s ξ : ℂ) * factor j ξ * h ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)) := by ring
        rw [← heq]
        exact hmul)
    simpa [ut, utx, zero_smul, add_zero] using hres.2
  have hux_x : ∀ j s x, HasDerivAt (fun r : ℝ => ux j s (x + r • EuclideanSpace.single j (1 : ℝ))) (uxx j s x) 0 := by
    intro j s x
    have hf_cont : Continuous (factor j) := by
      unfold factor
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).neg).mul
        continuous_const
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (r : ℝ) ξ => (k0 s ξ : ℂ) * factor j ξ * h ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)))
      (F' := fun (r : ℝ) ξ => (k0 s ξ : ℂ) * (factor j ξ) ^ 2 * h ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)))
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun r =>
        ((((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul hf_cont).mul
          h.continuous).mul (hphase_cont_x _)).aestronglyMeasurable)
      (hint_of_bound (fun ξ => (k0 s ξ : ℂ) * factor j ξ * h ξ * phase ξ (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)))
        (2 * Real.pi * (|s| + 1))
        ((((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul hf_cont).mul
          h.continuous).mul (hphase_cont_x _))
        fun ξ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase_norm, mul_one]
          have h1 : |k0 s ξ| * ‖factor j ξ‖ ≤ 2 * Real.pi * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by
            calc |k0 s ξ| * ‖factor j ξ‖ ≤ |s| * (2 * Real.pi * ‖ξ‖) :=
                  mul_le_mul (abs_k0_le s ξ) (hfactor_norm j ξ) (norm_nonneg _) (abs_nonneg _)
              _ = 2 * Real.pi * |s| * ‖ξ‖ := by ring
              _ ≤ 2 * Real.pi * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by gcongr; linarith; exact hnorm_le ξ
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      ((((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul (hf_cont.pow 2)).mul
        h.continuous).mul (hphase_cont_x _)).aestronglyMeasurable
      (Eventually.of_forall fun ξ r _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hphase_norm, mul_one]
        have h1 : |k0 s ξ| * ‖factor j ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by
          calc |k0 s ξ| * ‖factor j ξ‖ ^ 2 ≤ |s| * (2 * Real.pi * ‖ξ‖) ^ 2 :=
                mul_le_mul (abs_k0_le s ξ) (pow_le_pow_left₀ (norm_nonneg _) (hfactor_norm j ξ) 2)
                  (sq_nonneg _) (abs_nonneg _)
            _ = (2 * Real.pi) ^ 2 * |s| * ‖ξ‖ ^ 2 := by ring
            _ ≤ (2 * Real.pi) ^ 2 * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by gcongr; linarith; exact hnorm_sq_le ξ
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (integrable_poly_mul_norm h ((2 * Real.pi) ^ 2 * (|s| + 1)))
      (Eventually.of_forall fun ξ r _ => by
        have hshift : HasDerivAt (fun r' : ℝ => phase ξ (x + r' • EuclideanSpace.single j (1 : ℝ)))
            (factor j ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ))) r := by
          have hd0 : HasDerivAt (fun r' : ℝ => phase ξ (x + r • EuclideanSpace.single j (1 : ℝ) + r' • EuclideanSpace.single j (1 : ℝ)))
              (factor j ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ))) (r - r) := by
            simpa only [sub_self] using hphase_deriv j ξ (x + r • EuclideanSpace.single j (1 : ℝ))
          have hcomp := hd0.scomp (h := fun r' : ℝ => r' - r) r ((hasDerivAt_id' r).sub_const r)
          simp only [one_smul] at hcomp
          refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r' => ?_)
          show phase ξ (x + r' • EuclideanSpace.single j (1 : ℝ)) =
            phase ξ (x + r • EuclideanSpace.single j (1 : ℝ) + (r' - r) • EuclideanSpace.single j (1 : ℝ))
          rw [add_assoc, ← add_smul, add_sub_cancel]
        have hmul := hshift.const_mul ((k0 s ξ : ℂ) * factor j ξ * h ξ)
        have heq : (k0 s ξ : ℂ) * factor j ξ * h ξ * (factor j ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ))) =
            (k0 s ξ : ℂ) * (factor j ξ) ^ 2 * h ξ * phase ξ (x + r • EuclideanSpace.single j (1 : ℝ)) := by ring
        rw [← heq]
        exact hmul)
    simpa [ux, uxx, zero_smul, add_zero] using hres.2
  -- Wave equation: utt s x = ∑ j, uxx j s x
  have hpde : ∀ s x, utt s x = ∑ j : Fin (m + 1), uxx j s x := by
    intro s x
    have huxx_int : ∀ j : Fin (m + 1), Integrable (fun ξ : V => (k0 s ξ : ℂ) * (factor j ξ) ^ 2 * h ξ * phase ξ x) := by
      intro j
      have hf_cont : Continuous (factor j) := by
        unfold factor
        exact ((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).neg).mul
          continuous_const
      refine hint_of_bound (fun ξ => (k0 s ξ : ℂ) * (factor j ξ) ^ 2 * h ξ * phase ξ x)
        ((2 * Real.pi) ^ 2 * (|s| + 1))
        ((((Complex.continuous_ofReal.comp (hk0_cont.comp (continuous_const.prodMk continuous_id))).mul (hf_cont.pow 2)).mul
          h.continuous).mul (hphase_cont_x x))
        fun ξ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hphase_norm, mul_one]
          have h1 : |k0 s ξ| * ‖factor j ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by
            calc |k0 s ξ| * ‖factor j ξ‖ ^ 2 ≤ |s| * (2 * Real.pi * ‖ξ‖) ^ 2 :=
                  mul_le_mul (abs_k0_le s ξ) (pow_le_pow_left₀ (norm_nonneg _) (hfactor_norm j ξ) 2)
                    (sq_nonneg _) (abs_nonneg _)
              _ = (2 * Real.pi) ^ 2 * |s| * ‖ξ‖ ^ 2 := by ring
              _ ≤ (2 * Real.pi) ^ 2 * (|s| + 1) * (1 + ‖ξ‖) ^ 3 := by gcongr; linarith; exact hnorm_sq_le ξ
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    dsimp only [utt, uxx]
    rw [← integral_finsetSum _ fun j _ => huxx_int j]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hsum_f : (∑ j : Fin (m + 1), (factor j ξ) ^ 2) = -(((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) := by
      have hsq : ∀ j : Fin (m + 1), (factor j ξ) ^ 2 = -(((2 * Real.pi) ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) := by
        intro j
        simp only [factor, mul_pow, neg_sq, Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      simp_rw [hsq, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum]
      have hnorm_eq : ∑ j : Fin (m + 1), (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        congr 1; ext j; rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq]
      push_cast
      ring
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_f]
    simp only [k2, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  -- Initial data at s = 0
  have hu0 : u 0 0 = 0 := by simp [u, k0]
  have hux0 : ∀ j x, ux j 0 x = 0 := fun j x => by simp [ux, k0]
  have hut0 : ∀ x, ‖x‖ ≤ t + δ → ut 0 x = 0 := by
    intro x hx
    have hinv : ut 0 x = g x := by
      have hfourier : 𝓕 h x = g x := congr_fun (congr_arg DFunLike.coe (FourierTransform.fourier_fourierInv_eq g)) x
      rw [← hfourier, SchwartzMap.fourier_coe, Real.fourier_eq']
      simp only [ut, k1, zero_mul, Real.cos_zero, Complex.ofReal_one, one_mul, phase, smul_eq_mul, mul_comm (h _)]
    rw [hinv, hg x hx]
  -- Apply wave_zero_at_origin to real and imaginary parts
  have hre : (u t 0).re = 0 :=
    wave_zero_at_origin ht hδ
      (fun s x => (u s x).re) (fun s x => (ut s x).re) (fun s x => (utt s x).re)
      (fun j s x => (ux j s x).re) (fun j s x => (utx j s x).re) (fun j s x => (uxx j s x).re)
      (Complex.continuous_re.comp hut_cont)
      (Complex.continuous_re.comp hutt_cont)
      (fun j => Complex.continuous_re.comp (hux_cont j))
      (fun j => Complex.continuous_re.comp (hutx_cont j))
      (fun j => Complex.continuous_re.comp (huxx_cont j))
      (fun s x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hu_t s x))
      (fun s x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hut_t s x))
      (fun j s x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hux_t j s x))
      (fun j s x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hut_x j s x))
      (fun j s x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hux_x j s x))
      (fun s x => by rw [hpde s x, Complex.re_sum])
      (by rw [hu0]; rfl)
      (fun x hx => by rw [hut0 x hx]; rfl)
      (fun j x => by rw [hux0 j x]; rfl)
  have him : (u t 0).im = 0 :=
    wave_zero_at_origin ht hδ
      (fun s x => (u s x).im) (fun s x => (ut s x).im) (fun s x => (utt s x).im)
      (fun j s x => (ux j s x).im) (fun j s x => (utx j s x).im) (fun j s x => (uxx j s x).im)
      (Complex.continuous_im.comp hut_cont)
      (Complex.continuous_im.comp hutt_cont)
      (fun j => Complex.continuous_im.comp (hux_cont j))
      (fun j => Complex.continuous_im.comp (hutx_cont j))
      (fun j => Complex.continuous_im.comp (huxx_cont j))
      (fun s x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hu_t s x))
      (fun s x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hut_t s x))
      (fun j s x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hux_t j s x))
      (fun j s x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hut_x j s x))
      (fun j s x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hux_x j s x))
      (fun s x => by rw [hpde s x, Complex.im_sum])
      (by rw [hu0]; rfl)
      (fun x hx => by rw [hut0 x hx]; rfl)
      (fun j x => by rw [hux0 j x]; rfl)
  have hu_t0 : u t 0 = 0 := Complex.ext hre him
  simpa [u, k0, phase] using hu_t0

end

end OMA.P_mo_375406

theorem OMA.solution : type_of% @OMA.S_mo_375406.main := by
  intro n
  let V := EuclideanSpace ℝ (Fin n)
  let C : Set (ℝ × V) := {q : ℝ × V | ‖q.2‖ ≤ q.1}
  have hC_closed : IsClosed C := isClosed_le continuous_snd.norm continuous_fst
  refine Set.sInter_subset_of_mem ⟨?_, hC_closed⟩
  intro f hf
  have hwave : (wave : 𝓢'(ℝ × V, ℂ)) f =
      ∫ (t : ℝ), ∫ (ξ : V), multiplier t ξ * 𝓕⁻ (slice t f) ξ := rfl
  rw [hwave]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ≤ 0
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
    simp [multiplier, max_eq_right ht]
  · push Not at ht
    cases n with
    | zero =>
      have hslice0 : slice t f = 0 := by
        ext x
        have hx0 : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
        have hmem : (t, x) ∈ C := by show ‖x‖ ≤ t; rw [hx0]; exact ht.le
        have hnot : (t, x) ∉ tsupport f := fun h => (hf h) hmem
        change f (t, x) = 0
        exact image_eq_zero_of_notMem_tsupport hnot
      simp [hslice0]
    | succ m =>
      let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | (t, x) ∉ tsupport f}
      have hU_open : IsOpen U :=
        (isClosed_tsupport f).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
      have hKU : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) t ⊆ U := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact fun h => (hf h) hx
      obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) t).exists_thickening_subset_open hU_open hKU
      have hslice_zero : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖x‖ ≤ t + ε / 2 → slice t f x = 0 := by
        intro x hx
        have hxU : x ∈ U := by
          apply hthick
          rw [Metric.mem_thickening_iff]
          by_cases hle : ‖x‖ ≤ t
          · exact ⟨x, by rwa [Metric.mem_closedBall, dist_zero_right], by simpa using hε⟩
          · push Not at hle
            have hxpos : 0 < ‖x‖ := ht.trans hle
            refine ⟨(t / ‖x‖) • x, ?_, ?_⟩
            · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (div_pos ht hxpos), div_mul_cancel₀ _ hxpos.ne']
            · rw [dist_eq_norm]
              have hsub : x - (t / ‖x‖) • x = (1 - t / ‖x‖) • x := by
                rw [sub_smul, one_smul]
              rw [hsub, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr ((div_le_one hxpos).mpr hle.le))]
              have : (1 - t / ‖x‖) * ‖x‖ = ‖x‖ - t := by field_simp
              linarith
        change f (t, x) = 0
        exact image_eq_zero_of_notMem_tsupport hxU
      have hres := OMA.P_mo_375406.integral_sinc_fourierInv_eq_zero (slice t f) ht (half_pos hε) hslice_zero
      simpa [multiplier, max_eq_left ht.le] using hres
