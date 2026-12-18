import OMAStatements.S_mo_269404
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_269404
open Set MeasureTheory Filter Metric
open scoped Topology

namespace OMA.P_mo_269404

lemma box_bounds {R : ℝ} (y : Box R) :
    0 ≤ y.val.1 ∧ y.val.1 ≤ R ∧ 1 ≤ y.val.2 :=
  ⟨y.property.1.1, y.property.2.1, y.property.1.2⟩

lemma denominator_pos {R t : ℝ} (ht : -(1 / (2 * R)) < t) (hR : 1 ≤ R)
    (y : Box R) : 0 < t ^ 2 + 2 * t * y.val.1 + y.val.2 := by
  obtain ⟨hy, hyR, hb⟩ := box_bounds y
  by_cases h : 0 ≤ t
  · linarith [sq_nonneg t, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h) hy]
  · have h₁ := mul_le_mul_of_nonpos_left hyR (show 2 * t ≤ 0 by linarith)
    have h₂ := (div_lt_iff₀ (show 0 < 2 * R by linarith)).mp (show -1 / (2 * R) < t by rwa [neg_div])
    linarith [sq_nonneg t]

set_option maxHeartbeats 1000000 in
lemma analytic_remainder {R : ℝ} (hR : 1 ≤ R) (μ : Measure (Box R)) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℝ (remainder μ) (Ioi (-(1 / (2 * R)))) := by
  let q (z : ℂ) (y : Box R) := z ^ 2 + 2 * z * (y.val.1 : ℂ) + (y.val.2 : ℂ)
  let e : ℂ := ((-(1 / 2 : ℝ) : ℝ) : ℂ)
  let F (z : ℂ) (y : Box R) := q z y ^ e
  let D (z : ℂ) (y : Box R) := e * q z y ^ (e - 1) * (2 * z + 2 * (y.val.1 : ℂ))
  let U : Set ℂ := {z | ∀ y, q z y ∈ Complex.slitPlane}
  have hq : Continuous (fun p : ℂ × Box R ↦ q p.1 p.2) := by
    dsimp [q]
    fun_prop
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hh := (isCompact_univ : IsCompact (univ : Set (Box R))).eventually_forall_of_forall_eventually
      (P := fun w y ↦ q w y ∈ Complex.slitPlane) (x₀ := z) (fun y _ ↦
        hq.continuousAt (x := (z, y)).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (hz y)))
    change ∀ᶠ w in 𝓝 z, w ∈ U
    filter_upwards [hh] with w hw y
    exact hw y (mem_univ y)
  have hF (z : ℂ) (hz : z ∈ U) : Continuous (F z) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (continuousAt_cpow_const (b := e) (hz y)).comp
      (hq.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hD (z : ℂ) (hz : z ∈ U) : Continuous (D z) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hpow := (continuousAt_cpow_const (b := e - 1) (hz y)).comp
      (hq.comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (continuousAt_const.mul hpow).mul (by fun_prop)
  have hInt (z : ℂ) (hz : z ∈ U) : Integrable (F z) μ := by
    simpa using (hF z hz).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  have hdiff : DifferentiableOn ℂ (fun z ↦ ∫ y, F z y ∂μ) U := by
    intro z hz
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    have hcsub : closedBall z (r / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hsub
    let K := closedBall z (r / 2) ×ˢ (univ : Set (Box R))
    have hDcont : ContinuousOn (fun p : ℂ × Box R ↦ ‖D p.1 p.2‖) K := by
      apply ContinuousOn.norm
      intro p hp
      have hpow : ContinuousAt (fun b : ℂ × Box R ↦ q b.1 b.2 ^ (e - 1)) p :=
        (continuousAt_cpow_const (b := e - 1) (hcsub hp.1 p.2)).comp'
          (f := fun b : ℂ × Box R ↦ q b.1 b.2) (hq.continuousAt (x := p))
      exact ((continuousAt_const.mul hpow).mul (by fun_prop :
        ContinuousAt (fun p : ℂ × Box R ↦ 2 * p.1 + 2 * (p.2.val.1 : ℂ)) p)).continuousWithinAt
    obtain ⟨B, hB⟩ := ((isCompact_closedBall z (r / 2)).prod
      (isCompact_univ : IsCompact (univ : Set (Box R)))).bddAbove_image hDcont
    have hderiv (w : ℂ) (hw : w ∈ U) (y : Box R) : HasDerivAt (F · y) (D w y) w := by
      have hq' : HasDerivAt (q · y) (2 * w + 2 * (y.val.1 : ℂ)) w := by
        simpa [q, mul_assoc] using (((hasDerivAt_id w).fun_pow 2).add
          (((hasDerivAt_id w).const_mul (2 : ℂ)).mul_const (y.val.1 : ℂ))).add_const (y.val.2 : ℂ)
      exact hq'.cpow_const (hw y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun _ ↦ B) (closedBall_mem_nhds z (by linarith : 0 < r / 2))
      (Filter.Eventually.mono (show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz)
        fun w hw ↦ (hF w hw).aestronglyMeasurable)
      (hInt z hz) (hD z hz).aestronglyMeasurable
      (ae_of_all _ fun y w hw ↦ hB ⟨(w, y), ⟨hw, mem_univ y⟩, rfl⟩)
      (integrable_const B) (ae_of_all _ fun y w hw ↦ hderiv w (hcsub hw) y)).2.differentiableAt.differentiableWithinAt
  have hcast (t : ℝ) (y : Box R) :
      q (t : ℂ) y = ((t ^ 2 + 2 * t * y.val.1 + y.val.2 : ℝ) : ℂ) := by
    push_cast [q]
    rfl
  have hreal (t : ℝ) (ht : t ∈ Ioi (-(1 / (2 * R)))) : ∀ y,
      F (t : ℂ) y = ((1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2) : ℝ) : ℂ) := by
    intro y
    have hy := (denominator_pos ht hR y).le
    change q (t : ℂ) y ^ e = _
    rw [hcast, show e = ((-(1 / 2 : ℝ) : ℝ) : ℂ) from rfl, ← Complex.ofReal_cpow hy,
      Real.rpow_neg hy, ← Real.sqrt_eq_rpow, one_div]
  intro t ht
  have htU : (t : ℂ) ∈ U := fun y ↦ by
    change q (t : ℂ) y ∈ Complex.slitPlane
    rw [hcast]
    exact Complex.ofReal_mem_slitPlane.mpr (denominator_pos ht hR y)
  apply ((hdiff.analyticOnNhd hU t htU).re_ofReal).congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with w hw
  change (∫ y, F (w : ℂ) y ∂μ).re = remainder μ w
  simp_rw [hreal w hw]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  rfl

lemma disk_negative {t : ℝ} (ht : t < 0) : disk t = Real.sqrt (1 + t ^ 2) + t := by
  have hp (r : ℝ) : 0 < r ^ 2 + t ^ 2 := by nlinarith [sq_pos_of_ne_zero ht.ne]
  have hd (r : ℝ) : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + t ^ 2))
      (r / Real.sqrt (r ^ 2 + t ^ 2)) r := by
    have hd₀ : HasDerivAt (fun x : ℝ ↦ x ^ 2 + t ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id r).fun_pow 2).add_const (t ^ 2)
    convert hd₀.sqrt (hp r).ne' using 1
    simp [div_eq_mul_inv]
    ring
  have hc : Continuous (fun r : ℝ ↦ r / Real.sqrt (r ^ 2 + t ^ 2)) :=
    continuous_id.div (by fun_prop) (fun r ↦ (Real.sqrt_pos.2 (hp r)).ne')
  rw [disk, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
    (hc.intervalIntegrable 0 1)]
  simp [Real.sqrt_sq_eq_abs, abs_of_neg ht]

lemma analytic_disk (t : ℝ) : AnalyticAt ℝ (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) + x) t := by
  apply AnalyticAt.add _ analyticAt_id
  have h : AnalyticAt ℝ (fun x : ℝ ↦ 1 + x ^ 2) t := by fun_prop
  have hl := h.log (show 0 < 1 + t ^ 2 by positivity)
  have he := (hl.mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp'
  have heq : (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) =
      (fun x : ℝ ↦ Real.exp (Real.log (1 + x ^ 2) * (1 / 2))) := by
    funext x
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  rw [heq]
  exact he

end OMA.P_mo_269404

open OMA.P_mo_269404

theorem OMA.solution : type_of% @OMA.S_mo_269404.main := by
  intro R hR μ hμ V a hV ha
  rintro ⟨c, hc, heq⟩
  let d : ℝ := 1 / (2 * R)
  have hd : 0 < d := by dsimp [d]; positivity
  let f := fun t : ℝ ↦ remainder μ t + c * (Real.sqrt (1 + t ^ 2) + t)
  have hf : AnalyticOnNhd ℝ f (Ioi (-d)) :=
    fun t ht ↦ (analytic_remainder hR μ t ht).add ((analyticAt_const (v := c)).mul (analytic_disk t))
  let s := -(min a d / 2)
  have hs : s ∈ Ioo (-a) 0 ∧ s ∈ Ioi (-d) := by
    have hm := lt_min ha hd
    have hma := min_le_left a d
    have hmd := min_le_right a d
    exact ⟨⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, by change -d < s; dsimp [s]; linarith⟩
  have hfull : EqOn f (fun _ ↦ V) (Ioi (-d)) := by
    apply hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
      (convex_Ioi _).isPreconnected hs.2
    filter_upwards [isOpen_Ioo.mem_nhds hs.1] with t ht
    simpa [f, disk_negative ht.2] using heq t ht
  have hnon (t : ℝ) : 0 ≤ remainder μ t :=
    integral_nonneg fun _ ↦ by positivity
  by_cases hc0 : c = 0
  · let t := μ.real univ / V + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hft := hfull (show t ∈ Ioi (-d) from lt_trans (neg_lt_zero.mpr hd) ht)
    have hbound : remainder μ t ≤ μ.real univ * (1 / t) := by
      have he : (∫ _ : Box R, (1 / t) ∂μ) = μ.real univ * (1 / t) :=
        integral_const (1 / t)
      rw [← he, remainder]
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (integrable_const _)
      apply ae_of_all
      intro y
      obtain ⟨hy, _, hb⟩ := box_bounds y
      apply one_div_le_one_div_of_le ht
      apply Real.le_sqrt_of_sq_le
      change t ^ 2 ≤ t ^ 2 + 2 * t * y.val.1 + y.val.2
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.le) hy]
    have hVeq : remainder μ t = V := by simpa [f, hc0] using hft
    have hvle : V ≤ μ.real univ / t := by
      simpa [hVeq, div_eq_mul_inv] using hbound
    have hvle' := (le_div_iff₀ ht).mp hvle
    have ht' : t * V = μ.real univ + V := by dsimp [t]; field_simp
    linarith [mul_comm V t]
  · have hc' := lt_of_le_of_ne hc (Ne.symm hc0)
    let t := V / c + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hft := hfull (show t ∈ Ioi (-d) from lt_trans (neg_lt_zero.mpr hd) ht)
    have hct : c * t = V + c := by dsimp [t]; field_simp
    have hprod := mul_nonneg hc (Real.sqrt_nonneg (1 + t ^ 2))
    change remainder μ t + c * (Real.sqrt (1 + t ^ 2) + t) = V at hft
    rw [mul_add, hct] at hft
    linarith [hnon t]
