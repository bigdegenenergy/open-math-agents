import OMAStatements.S_mo_422540

open OMA.S_mo_422540
open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.P_mo_422540

variable {n : ℕ}

noncomputable def reflect (u w : UnitNormal n) : Euc n ≃ₗᵢ[ℝ] Euc n :=
  (ℝ ∙ ((u : Euc n) + (w : Euc n))).reflection

lemma reflect_apply (u w : UnitNormal n) (x : Euc n) :
    reflect u w x =
      (2 * (inner ℝ ((u : Euc n) + (w : Euc n)) x /
          ‖(u : Euc n) + (w : Euc n)‖ ^ 2)) • ((u : Euc n) + (w : Euc n)) - x := by
  rw [reflect, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,
    smul_smul]

lemma reflect_normal (u w : UnitNormal n)
    (h : 1 < ‖(u : Euc n) + (w : Euc n)‖ ^ 2) :
    reflect u w (u : Euc n) = (w : Euc n) := by
  have hnum : 2 * inner ℝ ((u : Euc n) + (w : Euc n)) (u : Euc n) =
      ‖(u : Euc n) + (w : Euc n)‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real,
      u.property, w.property, real_inner_comm (u : Euc n) (w : Euc n)]
    ring
  have hcoeff : 2 * (inner ℝ ((u : Euc n) + (w : Euc n)) (u : Euc n) /
      ‖(u : Euc n) + (w : Euc n)‖ ^ 2) = 1 := by
    rw [← mul_div_assoc, hnum, div_self (by linarith : ‖(u : Euc n) + (w : Euc n)‖ ^ 2 ≠ 0)]
  rw [reflect_apply, hcoeff, one_smul, add_sub_cancel_left]

lemma map_normalSpace (u w : UnitNormal n)
    (h : 1 < ‖(u : Euc n) + (w : Euc n)‖ ^ 2) :
    (NormalSpace u).map ((reflect u w).toLinearEquiv : Euc n →ₗ[ℝ] Euc n) =
      NormalSpace w := by
  unfold OMA.S_mo_422540.NormalSpace
  rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
  exact congrArg (fun v : Euc n => (ℝ ∙ v)ᗮ) (reflect_normal u w h)

noncomputable def reflectSpace (u w : UnitNormal n)
    (h : 1 < ‖(u : Euc n) + (w : Euc n)‖ ^ 2) : NormalSpace u ≃ₗᵢ[ℝ] NormalSpace w :=
  ((reflect u w).submoduleMap (NormalSpace u)).trans
    (LinearIsometryEquiv.ofEq _ _ (map_normalSpace u w h))

lemma reflectSpace_coe (u w : UnitNormal n)
    (h : 1 < ‖(u : Euc n) + (w : Euc n)‖ ^ 2) (x : NormalSpace u) :
    (reflectSpace u w h x : Euc n) = reflect u w (x : Euc n) := by
  rfl

/-- A continuous formula that agrees with the isometric parametrization near u. -/
noncomputable def chart (u : UnitNormal n) (p : UnitNormal n × ℝ) (x : NormalSpace u) :
    Euc n :=
  let s : Euc n := (u : Euc n) + (p.1 : Euc n)
  p.2 • (p.1 : Euc n) +
    ((2 * (inner ℝ s (x : Euc n) / max 1 (‖s‖ ^ 2))) • s - (x : Euc n))

lemma chart_continuous (u : UnitNormal n) :
    Continuous (fun q : (UnitNormal n × ℝ) × NormalSpace u => chart u q.1 q.2) := by
  have hw : Continuous (fun q : (UnitNormal n × ℝ) × NormalSpace u => (q.1.1 : Euc n)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hx : Continuous (fun q : (UnitNormal n × ℝ) × NormalSpace u => (q.2 : Euc n)) :=
    continuous_subtype_val.comp continuous_snd
  have hb : Continuous (fun q : (UnitNormal n × ℝ) × NormalSpace u => q.1.2) :=
    continuous_snd.comp continuous_fst
  unfold chart
  dsimp only
  have hsum : Continuous (fun q : (UnitNormal n × ℝ) × NormalSpace u =>
      (u : Euc n) + (q.1.1 : Euc n)) := continuous_const.add hw
  have hden : Continuous (fun q : (UnitNormal n × ℝ) × NormalSpace u =>
      max (1 : ℝ) (‖(u : Euc n) + (q.1.1 : Euc n)‖ ^ 2)) :=
    continuous_const.max (hsum.norm.pow 2)
  refine (hb.smul hw).add ((continuous_const.mul ((hsum.inner hx).div hden ?_)).smul hsum |>.sub hx)
  intro q
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

lemma chart_eq_slice (u : UnitNormal n) (p : UnitNormal n × ℝ)
    (h : 1 < ‖(u : Euc n) + (p.1 : Euc n)‖ ^ 2) (x : NormalSpace u) :
    chart u p x = slice p.1 p.2 (reflectSpace u p.1 h x) := by
  unfold chart slice
  dsimp only
  rw [reflectSpace_coe, reflect_apply, max_eq_right h.le]

lemma continuous_radonWithin (f : Euc n → ℝ) (hf : Continuous f) (r : ℕ) :
    Continuous (fun p : UnitNormal n × ℝ => radonWithin f p.1 p.2 r) := by
  have hnClosed : IsClosed {w : Euc n | ‖w‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  let : LocallyCompactSpace (UnitNormal n) := hnClosed.locallyCompactSpace
  rw [continuous_iff_continuousAt]
  intro p
  have hg : Continuous (fun q : UnitNormal n × ℝ =>
      ∫ x in closedBall (0 : NormalSpace p.1) (r : ℝ), f (chart p.1 q x)) :=
    continuous_parametric_integral_of_continuous
      (f := fun q x => f (chart p.1 q x)) (hf.comp (chart_continuous p.1))
      (isCompact_closedBall _ _)
  apply hg.continuousAt.congr_of_eventuallyEq
  have htest : Continuous (fun q : UnitNormal n × ℝ =>
      ‖(p.1 : Euc n) + (q.1 : Euc n)‖ ^ 2) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).norm.pow 2
  have hp : 1 < ‖(p.1 : Euc n) + (p.1 : Euc n)‖ ^ 2 := by
    rw [← two_smul ℝ (p.1 : Euc n), norm_smul, p.1.property]
    norm_num
  have hnear : ∀ᶠ q : UnitNormal n × ℝ in 𝓝 p,
      1 < ‖(p.1 : Euc n) + (q.1 : Euc n)‖ ^ 2 :=
    htest.continuousAt.eventually (eventually_gt_nhds hp)
  filter_upwards [hnear] with q hq
  let e := reflectSpace p.1 q.1 hq
  have hball : e ⁻¹' closedBall 0 (r : ℝ) = closedBall 0 (r : ℝ) := by
    ext x
    simp [mem_closedBall, dist_zero_right]
  have he := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x => f (slice q.1 q.2 x)) (closedBall 0 (r : ℝ))
  change (∫ x in e ⁻¹' closedBall 0 (r : ℝ), f (slice q.1 q.2 (e x))) = _ at he
  rw [hball] at he
  simp only [radonWithin, chart_eq_slice p.1 q hq]
  exact he.symm

lemma norm_le_norm_slice (w : UnitNormal n) (b : ℝ) (x : NormalSpace w) :
    ‖x‖ ≤ ‖slice w b x‖ := by
  have hx : inner ℝ (w : Euc n) (x : Euc n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  have hsq : ‖slice w b x‖ ^ 2 = ‖b • (w : Euc n)‖ ^ 2 + ‖(x : Euc n)‖ ^ 2 := by
    simp [slice, norm_add_sq_real, real_inner_smul_left, hx]
  change ‖(x : Euc n)‖ ≤ _
  nlinarith [norm_nonneg (x : Euc n), norm_nonneg (slice w b x), sq_nonneg ‖b • (w : Euc n)‖]

lemma compact_support_case (f : Euc n → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∀ (w : UnitNormal n) (b : ℝ), Integrable (fun x => f (slice w b x))) ∧
      Continuous (fun p : UnitNormal n × ℝ => radon f p.1 p.2) := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : Euc n)
  obtain ⟨r, hr⟩ := exists_nat_gt R
  have hsupport (w : UnitNormal n) (b : ℝ) :
      Function.support (fun x => f (slice w b x)) ⊆ closedBall (0 : NormalSpace w) (r : ℝ) := by
    intro x hx
    have hmem : slice w b x ∈ closedBall (0 : Euc n) R := hR (subset_tsupport f hx)
    rw [mem_closedBall, dist_zero_right] at hmem ⊢
    exact (norm_le_norm_slice w b x).trans (hmem.trans hr.le)
  constructor
  · intro w b
    have hc : Continuous (fun x => f (slice w b x)) :=
      hf.comp (continuous_const.add continuous_subtype_val)
    exact (integrableOn_iff_integrable_of_support_subset (hsupport w b)).mp
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  · convert continuous_radonWithin f hf r using 1
    funext p
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra h
    exact hx (hsupport p.1 p.2 h)

lemma tendsto_radonWithin (f : Euc n → ℝ) (w : UnitNormal n) (b : ℝ)
    (hi : Integrable (fun x => f (slice w b x))) :
    Tendsto (radonWithin f w b) atTop (𝓝 (radon f w b)) := by
  have h := tendsto_setIntegral_of_monotone
    (f := fun x => f (slice w b x))
    (s := fun r : ℕ => closedBall (0 : NormalSpace w) (r : ℝ))
    (fun _ => isClosed_closedBall.measurableSet)
    (fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.mpr h)) hi.integrableOn
  rw [iUnion_closedBall_nat, setIntegral_univ] at h
  exact h

lemma radonWithin_le (f : Euc n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (w : UnitNormal n) (b : ℝ) (hi : Integrable (fun x => f (slice w b x))) (r : ℕ) :
    radonWithin f w b r ≤ radon f w b := by
  exact setIntegral_le_integral hi (Eventually.of_forall (fun x => hf (slice w b x)))

lemma radonWithin_mono (f : Euc n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (w : UnitNormal n) (b : ℝ) (hi : Integrable (fun x => f (slice w b x)))
    {r s : ℕ} (hrs : r ≤ s) : radonWithin f w b r ≤ radonWithin f w b s := by
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall (fun x => hf (slice w b x)))
    (Eventually.of_forall (closedBall_subset_closedBall (Nat.cast_le.mpr hrs)))

set_option maxHeartbeats 1200000 in
lemma tails_iff (f : Euc n → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (b : ℝ) (hi : ∀ w : UnitNormal n, Integrable (fun x => f (slice w b x))) :
    Continuous (fun w : UnitNormal n => radon f w b) ↔ LocallyUniformTails f b := by
  have hparam : Continuous (fun w : UnitNormal n => (w, b)) :=
    continuous_id.prodMk continuous_const
  have hc (r : ℕ) : Continuous (fun w : UnitNormal n => radonWithin f w b r) := by
    change Continuous ((fun p : UnitNormal n × ℝ => radonWithin f p.1 p.2 r) ∘
      (fun w : UnitNormal n => (w, b)))
    exact (continuous_radonWithin f hf r).comp hparam
  constructor
  · intro h w₀ ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_radonWithin f w₀ b (hi w₀)).eventually
        (Ioo_mem_nhds (show radon f w₀ b - ε < radon f w₀ b by linarith)
          (show radon f w₀ b < radon f w₀ b + ε by linarith)))
    have hN' : radon f w₀ b - radonWithin f w₀ b N < ε := by
      have hlt := (hN N le_rfl).1
      linarith
    have hU : {w : UnitNormal n | radon f w b - radonWithin f w b N < ε} ∈ 𝓝 w₀ :=
      (h.sub (hc N)).continuousAt (Iio_mem_nhds hN')
    refine ⟨N, _, hU, ?_⟩
    intro w hw r hr
    rw [abs_of_nonneg (sub_nonneg.mpr (radonWithin_le f hn w b (hi w) r))]
    exact (sub_le_sub_left (radonWithin_mono f hn w b (hi w) hr) _).trans_lt hw
  · intro h
    rw [continuous_iff_continuousAt]
    intro w₀
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, U, hU, htail⟩ := h w₀ (ε / 3) (by positivity)
    have h₀ := htail w₀ (mem_of_mem_nhds hU) N le_rfl
    have hnear : ∀ᶠ w in 𝓝 w₀,
        dist (radonWithin f w b N) (radonWithin f w₀ b N) < ε / 3 :=
      Metric.continuousAt_iff'.mp (hc N).continuousAt (ε / 3) (by positivity)
    filter_upwards [hU, hnear] with w hw hdist
    have h₁ := htail w hw N le_rfl
    rw [Real.dist_eq] at hdist ⊢
    calc
      |radon f w b - radon f w₀ b| =
          |(radon f w b - radonWithin f w b N) +
            (radonWithin f w b N - radonWithin f w₀ b N) +
            (radonWithin f w₀ b N - radon f w₀ b)| := by ring_nf
      _ ≤ |radon f w b - radonWithin f w b N| +
          |radonWithin f w b N - radonWithin f w₀ b N| +
          |radonWithin f w₀ b N - radon f w₀ b| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < ε := by rw [abs_sub_comm (radonWithin f w₀ b N)]; linarith

end OMA.P_mo_422540

theorem OMA.solution : type_of% @OMA.S_mo_422540.main :=
  ⟨fun _ => OMA.P_mo_422540.compact_support_case, fun _ => OMA.P_mo_422540.tails_iff⟩
