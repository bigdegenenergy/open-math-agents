import OMAStatements.S_mo_371225

namespace OMA.P_mo_371225

open OMA.S_mo_371225 Set Metric Filter MeasureTheory
open scoped ContDiff ENNReal Topology Gradient InnerProductSpace

private theorem definingFunction (a x : E 3) (hx : dist x a = 1) :
    ∃ ρ : E 3 → ℝ, ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y, y ∈ ball a 1 ↔ ρ y < 0 := by
  refine ⟨fun y => ‖y - a‖ ^ 2 - 1, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  · change ‖x - a‖ ^ 2 - 1 = 0
    rw [← dist_eq_norm, hx]
    norm_num
  · have hf :
        HasFDerivAt (fun y : E 3 => ‖y - a‖ ^ 2)
          (2 • innerSL ℝ (x - a)) x := by
      have h := (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) a).norm_sq
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    rw [(hf.sub_const (1 : ℝ)).fderiv]
    intro hzero
    have h := congrArg (fun L : E 3 →L[ℝ] ℝ => L (x - a)) hzero
    simp only [two_smul, add_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      zero_apply] at h
    rw [← dist_eq_norm, hx] at h
    norm_num at h
  · intro y
    rw [mem_ball, dist_eq_norm]
    constructor
    · intro h
      nlinarith [mul_nonneg (norm_nonneg (y - a)) (sub_nonneg.mpr h.le)]
    · intro h
      by_contra! h'
      nlinarith [mul_nonneg (norm_nonneg (y - a)) (sub_nonneg.mpr h')]

private theorem smoothTwoBalls (a b : E 3) (hab : 2 < dist a b) :
    SmoothBoundary (ball a 1 ∪ ball b 1) := by
  have hopen : IsOpen (ball a 1 ∪ ball b 1) := isOpen_ball.union isOpen_ball
  rw [SmoothBoundary]
  intro x hx
  rw [hopen.frontier_eq, closure_union, closure_ball a one_ne_zero,
    closure_ball b one_ne_zero] at hx
  have hxa : 1 ≤ dist x a := le_of_not_gt (fun h => hx.2 (Or.inl h))
  have hxb : 1 ≤ dist x b := le_of_not_gt (fun h => hx.2 (Or.inr h))
  rcases hx.1 with ha | hb
  · have heq := le_antisymm (mem_closedBall.mp ha) hxa
    obtain ⟨ρ, hρ, hz, hd, hs⟩ := definingFunction a x heq
    have hfar : 1 < dist x b := by linarith [dist_triangle_left a b x]
    refine ⟨(closedBall b 1)ᶜ, ρ, isClosed_closedBall.isOpen_compl,
      fun h => (not_le_of_gt hfar) (mem_closedBall.mp h), hρ.contDiffOn, hz, hd, ?_⟩
    intro y hy
    exact (or_iff_left (fun hb' => hy (ball_subset_closedBall hb'))).trans (hs y)
  · have heq := le_antisymm (mem_closedBall.mp hb) hxb
    obtain ⟨ρ, hρ, hz, hd, hs⟩ := definingFunction b x heq
    have hfar : 1 < dist x a := by linarith [dist_triangle_left a b x]
    refine ⟨(closedBall a 1)ᶜ, ρ, isClosed_closedBall.isOpen_compl,
      fun h => (not_le_of_gt hfar) (mem_closedBall.mp h), hρ.contDiffOn, hz, hd, ?_⟩
    intro y hy
    exact (or_iff_right (fun ha' => hy (ball_subset_closedBall ha'))).trans (hs y)

private noncomputable def center : E 3 := EuclideanSpace.single (0 : Fin 3) (4 : ℝ)

private abbrev leftBall : Set (E 3) := ball 0 1
private noncomputable abbrev rightBall : Set (E 3) := ball center 1
private noncomputable abbrev domain : Set (E 3) := leftBall ∪ rightBall

private theorem center_dist : dist 0 center = 4 := by
  simp [center]

private theorem far_right {x : E 3} (hx : x ∈ rightBall) : 2 ≤ dist x 0 := by
  have h := mem_ball.mp hx
  linarith [dist_triangle_left (0 : E 3) center x, center_dist]

private theorem right_not_left {x : E 3} (hx : x ∈ rightBall) : x ∉ leftBall :=
  fun h => (not_lt_of_ge (far_right hx)) ((mem_ball.mp h).trans (by norm_num))

private theorem bounded_domain : Bornology.IsBounded domain :=
  isBounded_ball.union isBounded_ball

private instance : IsFiniteMeasure (dx domain) :=
  isFiniteMeasure_restrict.mpr (bounded_domain.measure_lt_top (μ := volume)).ne

private abbrev identity : Coeff 3 := ContinuousLinearMap.id ℝ (E 3)

set_option synthInstance.maxHeartbeats 120000 in
private theorem coeff_sobolev {n : ℕ} (Ω : Set (E n)) [IsFiniteMeasure (dx Ω)]
    (p : ℝ≥0∞) (C : Coeff n) : SobolevTwo Ω p (fun _ => C) := by
  refine ⟨0, 0, memLp_const C, memLp_const (0 : E n →L[ℝ] Coeff n),
    memLp_const (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E n) (Coeff n)), ?_⟩
  have h₂ : iteratedFDeriv ℝ 2 (fun _ : E n => C) = 0 :=
    iteratedFDeriv_const_of_ne (by decide) C
  intro ε hε
  refine ⟨fun _ => C, contDiff_const, ?_, ?_, ?_⟩
  · rw [← eLpNorm_norm]
    simpa only [Pi.sub_apply, sub_self, norm_zero, eLpNorm_zero'] using hε
  · rw [fderiv_fun_const, ← eLpNorm_enorm]
    simp only [Pi.sub_apply, Pi.zero_apply]
    have hz : ‖(0 - 0 : E n →L[ℝ] Coeff n)‖ₑ = 0 := by
      have hsub : (0 - 0 : E n →L[ℝ] Coeff n) = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        erw [sub_apply, zero_apply, sub_zero]
      rw [hsub]
      change (↑‖(0 : E n →L[ℝ] Coeff n)‖₊ : ℝ≥0∞) = 0
      exact ENNReal.coe_eq_zero.mpr (NNReal.eq ContinuousLinearMap.opNorm_zero)
    erw [hz]
    simpa only [eLpNorm_zero'] using hε
  · rw [h₂, ← eLpNorm_norm]
    simpa only [Pi.sub_apply, sub_self, norm_zero, eLpNorm_zero'] using hε

private theorem coercive_identity : Coercive domain (fun _ => identity) 1 0 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro u _
  simp [energy, pow_two]

private noncomputable def cutoff : ContDiffBump (0 : E 3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def forcing : E 3 → ℝ := leftBall.indicator (fun _ => 1)

private noncomputable def solution : State 3 := ⟨forcing, 0, cutoff⟩

private theorem cutoff_left {x : E 3} (hx : x ∈ leftBall) : cutoff x = 1 :=
  cutoff.one_of_mem_closedBall (ball_subset_closedBall hx)

private theorem cutoff_right {x : E 3} (hx : x ∈ rightBall) : cutoff x = 0 :=
  cutoff.zero_of_le_dist (far_right hx)

private theorem forcing_mem (p : ℝ≥0∞) : MemLp forcing p (dx domain) :=
  (memLp_const (1 : ℝ)).indicator isOpen_ball.measurableSet

private theorem solution_hOne : HOne domain solution := by
  refine ⟨forcing_mem 2, MemLp.zero, ?_⟩
  intro ε hε
  refine ⟨cutoff, cutoff.contDiff, ?_, ?_, ?_⟩
  · have heq : ((cutoff : E 3 → ℝ) - forcing) =ᵐ[dx domain] (0 : E 3 → ℝ) := by
      filter_upwards [ae_restrict_mem (isOpen_ball.union isOpen_ball :
          IsOpen domain).measurableSet] with x hx
      rcases hx with hx | hx
      · simp [forcing, cutoff_left hx, indicator_of_mem hx]
      · simp [forcing, cutoff_right hx, indicator_of_notMem (right_not_left hx)]
    change eLpNorm ((cutoff : E 3 → ℝ) - forcing) 2 (dx domain) < ε
    simpa [eLpNorm_congr_ae heq] using hε
  · have hgrad : (∇ (cutoff : E 3 → ℝ)) =ᵐ[dx domain] (0 : E 3 → E 3) := by
      filter_upwards [ae_restrict_mem (isOpen_ball.union isOpen_ball :
          IsOpen domain).measurableSet] with x hx
      rcases hx with hx | hx
      · have heq : (cutoff : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
          mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hy => cutoff_left hy
        simpa using heq.gradient_eq
      · have heq : (cutoff : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
          mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hy => cutoff_right hy
        simpa using heq.gradient_eq
    change eLpNorm (∇ (cutoff : E 3 → ℝ) - 0) 2 (dx domain) < ε
    simpa [eLpNorm_congr_ae hgrad] using hε
  · change eLpNorm ((cutoff : E 3 → ℝ) - (cutoff : E 3 → ℝ)) 2 (ds domain) < ε
    simpa using hε

private theorem solution_weak :
    WeakSolution domain (fun _ => identity) 1 0 forcing solution := by
  refine ⟨solution_hOne, ?_⟩
  intro v hv
  constructor
  · have hvInt : Integrable v.val (dx domain) := hv.1.integrable (by norm_num)
    have heq : (fun x => forcing x * v.val x) = leftBall.indicator v.val := by
      funext x
      by_cases hx : x ∈ leftBall <;> simp [forcing, hx]
    rw [heq]
    exact hvInt.indicator isOpen_ball.measurableSet
  · simp [energy, solution]

private theorem no_positive_kernel (G : E 3 → E 3 → ℝ)
    (hG : Represents domain (fun _ => identity) 1 0 G) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ closure domain, ∀ y ∈ closure domain, x ≠ y → c ≤ G x y) :
    False := by
  have hrep := hG 2 forcing solution (by norm_num) (forcing_mem _) solution_weak
  have hrepRight := ae_restrict_of_ae_restrict_of_subset
    (subset_union_right : rightBall ⊆ domain) hrep
  have hrightPos : 0 < volume rightBall := measure_ball_pos volume _ one_pos
  have hrne : volume.restrict rightBall ≠ 0 := by
    intro heq
    have h := congrArg (fun μ : Measure (E 3) => μ univ) heq
    exact hrightPos.ne' (by simpa [Measure.restrict_apply_univ] using h)
  haveI : (ae (volume.restrict rightBall)).NeBot := ae_neBot.2 hrne
  obtain ⟨x, hx, hGint, hxeq⟩ :=
    ((ae_restrict_mem (μ := volume) (s := rightBall) isOpen_ball.measurableSet).and
      hrepRight).exists
  have hxzero : solution.val x = 0 := by
    simp [solution, forcing, right_not_left hx]
  have hdom_pos : 0 < dx domain leftBall := by
    rw [dx, Measure.restrict_apply isOpen_ball.measurableSet,
      inter_eq_left.mpr (subset_union_left : leftBall ⊆ domain)]
    exact measure_ball_pos volume _ one_pos
  have hpos : 0 < ∫ y, leftBall.indicator (fun _ => c) y ∂dx domain := by
    rw [integral_indicator_const c isOpen_ball.measurableSet, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hdom_pos.ne' (measure_ne_top _ _)) hc
  have hmono : (∫ y, leftBall.indicator (fun _ => c) y ∂dx domain) ≤
      ∫ y, G x y * forcing y ∂dx domain := by
    apply integral_mono_ae ((integrable_const c).indicator isOpen_ball.measurableSet) hGint
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ leftBall
      · simp only [indicator_of_mem hy, forcing, mul_one]
        exact hbound x (subset_closure (Or.inr hx)) y (subset_closure (Or.inl hy))
          (fun heq => right_not_left hx (heq.symm ▸ hy))
      · simp [forcing, hy]
  exact (lt_of_lt_of_le hpos hmono).ne' (hxeq.symm.trans hxzero)

end OMA.P_mo_371225

open OMA.S_mo_371225 OMA.P_mo_371225 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371225.main) := by
  intro h
  have hopen : IsOpen domain := Metric.isOpen_ball.union Metric.isOpen_ball
  have hsmooth : SmoothBoundary domain := smoothTwoBalls 0 center (by rw [center_dist]; norm_num)
  obtain ⟨G, hG, c, hc, hbound⟩ :=
    h 3 domain 3 3 (fun _ => identity) 1 0 (by norm_num) hopen bounded_domain hsmooth
      (by norm_num) (by norm_num) (coeff_sobolev domain _ identity) (MeasureTheory.memLp_const _)
      MeasureTheory.MemLp.zero
      (by intros; simp [identity])
      (by
        refine ⟨1, 1, zero_lt_one, ?_⟩
        intros
        simp [identity])
      coercive_identity
  exact no_positive_kernel G hG c hc hbound
