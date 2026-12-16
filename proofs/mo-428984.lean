import OMAStatements.S_mo_428984

namespace OMA.P_mo_428984

open OMA.S_mo_428984
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

private theorem moment_continuous (v : E) (n : ℕ) :
    Continuous (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ n) :=
  (continuous_const.inner continuous_subtype_val).pow n

private theorem mass_eq_moment (μ : Measure Sphere) (v : E) :
    moment μ 0 v = μ.real univ := by
  simp [moment]

private theorem second_moment_pos_iff (μ : Measure Sphere) [IsFiniteMeasure μ] (v : E) :
    0 < moment μ 2 v ↔ 0 < μ {x | ⟪v, (x : E)⟫_ℝ ≠ 0} := by
  unfold moment
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _)
    ((moment_continuous v 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp [Function.support]

private theorem constant_on_nonnegative {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ s > 0, HasDerivAt f 0 s)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  obtain ⟨s, hs, he⟩ :=
    exists_deriv_eq_slope f ht (hc.mono fun _ hx => hx.1)
      (fun s hs => (hd s hs.1).differentiableAt.differentiableWithinAt)
  rw [(hd s hs.1).deriv] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr ht.ne'))

private theorem exponential_solution {f : ℝ → ℝ} (a : ℝ)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ s > 0, HasDerivAt f (-a * f s) s)
    {t : ℝ} (ht : 0 ≤ t) : f t = Real.exp (-a * t) * f 0 := by
  have hexp : Continuous (fun s : ℝ => Real.exp (a * s)) := by fun_prop
  have hconst := constant_on_nonnegative (hexp.continuousOn.mul hc) ?_ ht
  · change Real.exp (a * t) * f t = Real.exp (a * 0) * f 0 at hconst
    simp only [mul_zero, Real.exp_zero, one_mul] at hconst
    rw [← hconst, ← mul_assoc, ← Real.exp_add]
    simp
  · intro s hs
    have hE : HasDerivAt (fun r : ℝ => Real.exp (a * r)) (Real.exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).exp
    convert hE.mul (hd s hs) using 1 <;> first | rfl | ring

private theorem mass_constant {μ : ℝ → Measure Sphere} (h : HeatFlow μ)
    {t : ℝ} (ht : 0 ≤ t) : (μ t) univ = (μ 0) univ := by
  have := h.finite t ht
  have := h.finite 0 le_rfl
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ t) _) (measure_ne_top (μ 0) _)).mp
  change (μ t).real univ = (μ 0).real univ
  rw [← mass_eq_moment (μ t) 0, ← mass_eq_moment (μ 0) 0]
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r => moment (μ r) 0 0) 0 s := by
    simpa only [Nat.cast_zero, zero_mul, sub_zero] using h.equation 0 0 s hs
  exact constant_on_nonnegative (h.continuous _ (moment_continuous 0 0)) hd ht

private theorem first_moment {μ : ℝ → Measure Sphere} (h : HeatFlow μ)
    {t : ℝ} (ht : 0 ≤ t) (v : E) :
    moment (μ t) 1 v = Real.exp (-2 * t) * moment (μ 0) 1 v := by
  have hc : ContinuousOn (fun s => moment (μ s) 1 v) (Ici 0) :=
    h.continuous _ (moment_continuous v 1)
  refine exponential_solution 2 hc ?_ ht
  intro s hs
  have hd := h.equation 1 v s hs
  have he :
      (1 : ℝ) * (1 - 1) * ‖v‖ ^ 2 * moment (μ s) (1 - 2) v -
        1 * (1 + 1) * moment (μ s) 1 v = -2 * moment (μ s) 1 v := by ring
  rw [← he]
  simpa only [Nat.cast_one] using hd

private theorem second_moment {μ : ℝ → Measure Sphere} (h : HeatFlow μ)
    {t : ℝ} (ht : 0 ≤ t) (v : E) :
    moment (μ t) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3 =
      Real.exp (-6 * t) * (moment (μ 0) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3) := by
  let c := ‖v‖ ^ 2 * (μ 0).real univ / 3
  change moment (μ t) 2 v - c = Real.exp (-6 * t) * (moment (μ 0) 2 v - c)
  refine exponential_solution 6 ((h.continuous _ (moment_continuous v 2)).sub continuousOn_const)
    ?_ ht
  intro s hs
  have hmass : moment (μ s) 0 v = (μ 0).real univ := by
    rw [mass_eq_moment, Measure.real, mass_constant h hs.le]
    rfl
  have he :
      (2 : ℝ) * (2 - 1) * ‖v‖ ^ 2 * moment (μ s) (2 - 2) v -
        2 * (2 + 1) * moment (μ s) 2 v = -6 * (moment (μ s) 2 v - c) := by
    rw [Nat.sub_self, hmass]
    dsimp [c]
    ring
  change HasDerivAt (fun r => moment (μ r) 2 v - c) (-6 * (moment (μ s) 2 v - c)) s
  rw [← he]
  simpa only [Nat.cast_ofNat] using (h.equation 2 v s hs).sub_const c

private theorem conditions_preserved {μ : ℝ → Measure Sphere} (h : HeatFlow μ)
    (h₀ : MinkowskiConditions (μ 0)) {t : ℝ} (ht : 0 ≤ t) :
    MinkowskiConditions (μ t) := by
  refine ⟨fun v => by rw [first_moment h ht, h₀.1 v, mul_zero], ?_⟩
  intro v hv
  have := h.finite 0 le_rfl
  have := h.finite t ht
  apply (second_moment_pos_iff (μ t) v).mp
  have hpos := (second_moment_pos_iff (μ 0) v).mpr (h₀.2 v hv)
  let c := ‖v‖ ^ 2 * (μ 0).real univ / 3
  let a := Real.exp (-6 * t)
  have ha : 0 < a := Real.exp_pos _
  have ha' : a ≤ 1 := by
    dsimp [a]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc : 0 ≤ c := by
    exact div_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (by norm_num)
  have hq : moment (μ t) 2 v - c = a * (moment (μ 0) 2 v - c) :=
    second_moment h ht v
  calc
    0 < a * moment (μ 0) 2 v + (1 - a) * c :=
      add_pos_of_pos_of_nonneg (mul_pos ha hpos) (mul_nonneg (sub_nonneg.mpr ha') hc)
    _ = moment (μ t) 2 v := by linarith only [hq]

private theorem eventual_upper_bound {a : ℝ} {f g : ℝ → ℝ} (ha : 0 < a)
    (hd : ∀ t > 0, HasDerivAt f (-a * f t + g t) t)
    (hg : Tendsto g atTop (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in atTop, f t < b := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hg.eventually_lt_const (show 0 < a * (b / 2) from mul_pos ha (half_pos hb)))
  let T := max 1 T₀
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT₀T : T₀ ≤ T := le_max_right _ _
  let F := fun t => Real.exp (a * t) * (f t - b / 2)
  have hF (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (Real.exp (a * t) * (g t - a * (b / 2))) t := by
    have hE : HasDerivAt (fun r : ℝ => Real.exp (a * r)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    unfold F
    convert hE.mul ((hd t ht).sub_const (b / 2)) using 1 <;> first | rfl | ring
  have hant : AntitoneOn F (Ici T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun t => Real.exp (a * t) * (g t - a * (b / 2)))
    · intro t ht
      exact (hF t (hT.trans_le ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hF t (hT.trans_le (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hT₀ t (hT₀T.trans (interior_subset ht))).le)
  have hdecay : Tendsto (fun t => Real.exp (-a * t) * F T) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr ha)).mpr tendsto_id)).mul_const (F T)
  filter_upwards [eventually_ge_atTop T, hdecay.eventually_lt_const (half_pos hb)]
    with t ht hsmall
  have hle := mul_le_mul_of_nonneg_left (hant (mem_Ici.mpr le_rfl) ht ht)
    (Real.exp_pos (-a * t)).le
  have hprod : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero]
  change Real.exp (-a * t) * (Real.exp (a * t) * (f t - b / 2)) ≤ _ at hle
  rw [← mul_assoc, hprod, one_mul] at hle
  linarith only [hle, hsmall]

private theorem forced_decay {a : ℝ} {f g : ℝ → ℝ} (ha : 0 < a)
    (hd : ∀ t > 0, HasDerivAt f (-a * f t + g t) t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => eventual_upper_bound ha hd hg hb⟩
  intro b hb
  have hneg (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun r => -f r) (-a * (-f t) + -g t) t := by
    convert (hd t ht).neg using 1 <;> first | rfl | ring
  have hgneg : Tendsto (fun t => -g t) atTop (𝓝 0) := by simpa using hg.neg
  filter_upwards [eventual_upper_bound ha hneg hgneg (neg_pos.mpr hb)] with t ht
  exact neg_lt_neg_iff.mp ht

private theorem moment_convergence {μ : ℝ → Measure Sphere} (heat : HeatFlow μ)
    (h₀ : MinkowskiConditions (μ 0)) (v : E) (n : ℕ) :
    Tendsto (fun t => moment (μ t) n v) atTop
      (𝓝 (roundMoment ((μ 0).real univ) v n)) := by
  let m := (μ 0).real univ
  induction n using Nat.twoStepInduction with
  | zero =>
    change Tendsto (fun t => moment (μ t) 0 v) atTop (𝓝 m)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [mass_eq_moment, Measure.real, mass_constant heat ht]
    rfl
  | one =>
    change Tendsto (fun t => moment (μ t) 1 v) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [first_moment heat ht, h₀.1 v, mul_zero]
  | more n ih _ =>
    let a := ((n : ℝ) + 2) * ((n : ℝ) + 3)
    let b := ((n : ℝ) + 2) * ((n : ℝ) + 1) * ‖v‖ ^ 2
    let c := roundMoment m v (n + 2)
    let d := roundMoment m v n
    have ha : 0 < a := by dsimp [a]; positivity
    have hbalance : a * c = b * d := by
      have hn : (n : ℝ) + 3 ≠ 0 := by positivity
      dsimp [a, b, c, d]
      rw [roundMoment]
      field_simp [hn]
    have hg : Tendsto (fun t => b * (moment (μ t) n v - d)) atTop (𝓝 0) := by
      have hi : Tendsto (fun t => moment (μ t) n v) atTop (𝓝 d) := ih
      simpa only [sub_self, mul_zero] using (hi.sub (tendsto_const_nhds (x := d))).const_mul b
    have hd (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun r => moment (μ r) (n + 2) v - c)
          (-a * (moment (μ t) (n + 2) v - c) + b * (moment (μ t) n v - d)) t := by
      have he : -a * (moment (μ t) (n + 2) v - c) + b * (moment (μ t) n v - d) =
          b * moment (μ t) n v - a * moment (μ t) (n + 2) v := by
        linear_combination hbalance
      rw [he]
      have hder := (heat.equation (n + 2) v t ht).sub_const c
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat] at hder
      convert hder using 1 <;> first | rfl | (dsimp [a, b]; ring)
    have hx := (forced_decay ha hd hg).add (tendsto_const_nhds (x := c))
    simpa only [zero_add, sub_add_cancel] using hx

private theorem surface_embedding (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    ∃ e : Sphere → E, Topology.IsEmbedding e ∧ range e = frontier (K : Set E) := by
  obtain ⟨e, _, _, he⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall K.convex hK K.isCompact.isBounded
  refine ⟨e.symm ∘ Subtype.val, e.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  rw [range_comp, Subtype.range_val]
  change e.symm '' Metric.sphere (0 : E) 1 = frontier (K : Set E)
  rw [← he]
  exact e.toEquiv.symm_image_image _

end OMA.P_mo_428984

open OMA.S_mo_428984 OMA.P_mo_428984
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_428984.main := by
  classical
  intro minkowski μ heat K₀ initial
  have h₀ := (minkowski.characterization (μ 0) (heat.finite 0 le_rfl)).mp ⟨K₀, initial⟩
  have hex (t : ℝ) (ht : 0 ≤ t) : ∃ K : ConvexBody E, Realizes K (μ t) :=
    (minkowski.characterization (μ t) (heat.finite t ht)).mpr (conditions_preserved heat h₀ ht)
  let K (t : ℝ) : ConvexBody E :=
    if ht : 0 < t then (hex t ht.le).choose else K₀
  have hstart : K 0 = K₀ := by simp [K]
  have hreal (t : ℝ) (ht : 0 ≤ t) : Realizes (K t) (μ t) := by
    rcases ht.eq_or_lt with rfl | hpos
    · simpa only [hstart] using initial
    · simpa only [K, dif_pos hpos] using (hex t hpos.le).choose_spec
  refine ⟨K, hstart, hreal, fun t ht => surface_embedding (K t) (hreal t ht).1,
    ?_, ?_, fun _ ht => mass_constant heat ht, fun _ ht v => second_moment heat ht v,
    fun n v => moment_convergence heat h₀ v n⟩
  · intro t ht L hL
    exact minkowski.uniqueness (μ t) (K t) L (heat.finite t ht) (hreal t ht) hL
  · intro f hf N hN
    refine (heat.continuous f hf).congr (fun t ht => ?_)
    have hmap := integral_map (μ := boundaryArea (K t))
      (hN t ht).1.aemeasurable hf.aestronglyMeasurable
    rw [(hN t ht).2] at hmap
    exact hmap.symm
