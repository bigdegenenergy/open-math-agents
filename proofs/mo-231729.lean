import OMAStatements.S_mo_231729

open OMA.S_mo_231729
open RKHS MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace OMA.P_mo_231729

lemma measurable_from_dist {E H : Type} [MeasurableSpace E] [MetricSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (k : E → H) (hdist : ∀ y : E, Measurable (fun x : E => dist (k x) (k y))) :
    Measurable k := by
  classical
  have hball (y : E) (r : ℝ) : MeasurableSet (k ⁻¹' Metric.ball (k y) r) :=
    measurableSet_lt (hdist y) measurable_const
  apply measurable_of_isOpen
  intro U hU
  let S : Set (Set H) := {s | ∃ (x : E) (r : ℝ), s = Metric.ball (k x) r ∧ s ⊆ U}
  have hS : ∀ s ∈ S, IsOpen s := by
    rintro s ⟨x, r, rfl, _⟩
    exact Metric.isOpen_ball
  obtain ⟨T, hTc, hTS, hT⟩ := isOpen_sUnion_countable S hS
  have heq : k ⁻¹' U = k ⁻¹' ⋃₀ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU (k x) hx
      exact ⟨Metric.ball (k x) r, ⟨x, r, rfl, hsub⟩, Metric.mem_ball_self hr⟩
    · rintro ⟨s, ⟨y, r, rfl, hsub⟩, hx⟩
      exact hsub hx
  rw [heq, ← hT, Set.sUnion_eq_biUnion]
  simp only [Set.preimage_iUnion]
  apply MeasurableSet.biUnion hTc
  intro s hs
  obtain ⟨y, r, rfl, _⟩ := hTS hs
  exact hball y r

lemma measurable_from_inner {E H : Type} [MeasurableSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] (k : E → H)
    (hd : Measurable (fun x : E => ⟪k x, k x⟫))
    (hc : ∀ y : E, Measurable (fun x : E => ⟪k x, k y⟫)) :
    Measurable k := by
  apply measurable_from_dist k
  intro y
  have h : Measurable (fun x : E => Real.sqrt (⟪k x, k x⟫ - 2 * ⟪k x, k y⟫ + ‖k y‖ ^ 2)) :=
    ((hd.sub ((hc y).const_mul 2)).add measurable_const).sqrt
  have heq : (fun x : E => dist (k x) (k y)) =
      (fun x : E => Real.sqrt (⟪k x, k x⟫ - 2 * ⟪k x, k y⟫ + ‖k y‖ ^ 2)) := by
    funext x
    rw [dist_eq_norm, real_inner_self_eq_norm_sq, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  exact h

variable {E H : Type} [MeasurableSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  [RKHS ℝ H E ℝ]

lemma reproduces (f : H) (x : E) : ⟪f, kerFun (𝕜 := ℝ) H x (1 : ℝ)⟫ = f x := by
  rw [inner_kerFun, Real.inner_apply, mul_one]

lemma kernelMeasurable [MeasurableSpace H] [BorelSpace H]
    (hm : Measurable (fun p : E × E => (kerFun (𝕜 := ℝ) H p.2 (1 : ℝ)) p.1)) :
    Measurable (fun x : E => kerFun (𝕜 := ℝ) H x (1 : ℝ)) := by
  apply measurable_from_inner
  · simp only [reproduces]
    have hpair : Measurable (fun x : E => (x, x)) := measurable_id.prodMk measurable_id
    simpa only [Function.comp_def] using hm.comp hpair
  · intro y
    simp only [reproduces]
    have hpair : Measurable (fun x : E => (y, x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using hm.comp hpair

lemma kernelBound (C : ℝ)
    (hC : ∀ x y : E, |(kerFun (𝕜 := ℝ) H y (1 : ℝ)) x| ≤ C) (x : E) :
    ‖kerFun (𝕜 := ℝ) H x (1 : ℝ)‖ ≤ max C 1 := by
  let v := kerFun (𝕜 := ℝ) H x (1 : ℝ)
  change ‖v‖ ≤ max C 1
  have hx : ‖v‖ ^ 2 ≤ C := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪v, kerFun (𝕜 := ℝ) H x (1 : ℝ)⟫ ≤ C
    rw [reproduces]
    exact (le_abs_self _).trans (hC x x)
  have hn := norm_nonneg v
  have h1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have h2 : C ≤ max C 1 := le_max_left _ _
  by_contra! hlt
  have hp : 0 ≤ (‖v‖ - 1) * ‖v‖ := mul_nonneg (by linarith) hn
  nlinarith

end OMA.P_mo_231729

open OMA.P_mo_231729

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  classical
  intro E mE H nH iH cH sH rH hm C hC μ fμ
  borelize H
  let k : E → H := fun x => kerFun (𝕜 := ℝ) H x (1 : ℝ)
  have hk : Measurable k := kernelMeasurable hm
  have hi : Integrable k μ :=
    Integrable.of_bound hk.stronglyMeasurable.aestronglyMeasurable (max C 1)
      (Filter.Eventually.of_forall (kernelBound C hC))
  refine ⟨hi, ?_, ?_⟩
  · intro f
    have h := (innerSL ℝ f).integral_comp_comm hi
    simpa only [innerSL_apply_apply, k, reproduces] using h
  · intro y
    let L : H →L[ℝ] ℝ := ContinuousLinearMap.proj y ∘L RKHS.coeCLM ℝ
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      RKHS.coeCLM_apply, k] using (L.integral_comp_comm hi).symm
