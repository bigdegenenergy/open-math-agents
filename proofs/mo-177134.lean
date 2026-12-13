import OMAStatements.S_mo_177134
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open OMA.S_mo_177134
open Filter Topology MeasureTheory

namespace OMA.P_mo_177134

lemma p_bounds (x : ℝ) : 0 < p x ∧ p x < 1 :=
  ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩

lemma p_deriv (x : ℝ) : HasDerivAt p (p x * (1 - p x)) x :=
  Real.hasDerivAt_sigmoid x

lemma p_cont : Continuous p := continuous_iff_continuousAt.mpr fun x =>
  (p_deriv x).continuousAt

lemma p_top : Tendsto p atTop (𝓝 1) := Real.tendsto_sigmoid_atTop

lemma p_bot : Tendsto p atBot (𝓝 0) := Real.tendsto_sigmoid_atBot

lemma p_integrable : Integrable (fun x => p x * (1 - p x)) := by
  have hc : Continuous (fun x => p x * (1 - p x)) :=
    p_cont.mul (continuous_const.sub p_cont)
  refine integrable_of_intervalIntegral_norm_tendsto 1
    (fun r : ℝ => (hc.intervalIntegrable (-r) r).1)
    tendsto_neg_atTop_atBot tendsto_id ?_
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (p_bounds _).1.le
    (sub_nonneg.mpr (p_bounds _).2.le))]
  have he (r : ℝ) : (∫ x in (-r)..r, p x * (1 - p x)) = p r - p (-r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p_deriv x)
      (hc.intervalIntegrable _ _)
  simpa only [he, sub_zero, Function.comp_apply] using p_top.sub (p_bot.comp tendsto_neg_atTop_atBot)

noncomputable def weight (s x : ℝ) := p x * (1 - p x) * (p x * p (x - s))

lemma weight_cont (s : ℝ) : Continuous (weight s) :=
  (p_cont.mul (continuous_const.sub p_cont)).mul
    (p_cont.mul (p_cont.comp (continuous_id.sub continuous_const)))

lemma weight_bound (s x : ℝ) : ‖weight s x‖ ≤ p x * (1 - p x) := by
  have hx := p_bounds x
  have hy := p_bounds (x - s)
  have hb : 0 ≤ p x * (1 - p x) := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb (mul_nonneg hx.1.le hy.1.le))]
  exact mul_le_of_le_one_right hb (mul_le_one₀ hx.2.le hy.1.le hy.2.le)

lemma weight_integrable (s : ℝ) : Integrable (weight s) :=
  p_integrable.mono' (weight_cont s).aestronglyMeasurable (ae_of_all _ (weight_bound s))

lemma weight_limit : Tendsto (fun s => ∫ x, weight s x) (𝓝 (0 : ℝ))
    (𝓝 (∫ x, weight 0 x)) :=
  tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun s => (weight_cont s).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ (weight_bound s)) p_integrable
    (ae_of_all _ fun x => show ContinuousAt (fun s => weight s x) 0 from
      (continuous_const.mul (continuous_const.mul
        (p_cont.comp (continuous_const.sub continuous_id)))).continuousAt)

lemma weight_integral_zero : (∫ x, weight 0 x) = 1 / 3 := by
  have hd (x : ℝ) : HasDerivAt (fun x => p x ^ 3 / 3) (weight 0 x) x := by
    convert ((p_deriv x).pow 3).div_const 3 using 1
    <;> (try rfl) <;> (try simp [weight]) <;> (try ring)
  simpa using integral_of_hasDerivAt_of_tendsto hd (weight_integrable 0)
    ((p_bot.pow 3).div_const 3) ((p_top.pow 3).div_const 3)

lemma bracket_eq (q z : ℝ) : bracket q z = z ^ 2 * (z - q) := by
  unfold bracket
  ring

lemma shifted_eq (s t : ℝ) : shifted s t = (Real.exp s - 1) * weight s (t + s) := by
  rw [shifted, bracket_eq, weight, add_sub_cancel_right]
  unfold p
  rw [show -(t + s) = -t - s by ring, Real.exp_sub]
  have ht := Real.exp_pos (-t)
  have hs := Real.exp_pos s
  have ha : 1 + Real.exp (-t) / Real.exp s ≠ 0 := by positivity
  have hb : 1 + Real.exp (-t) ≠ 0 := by positivity
  field_simp
  <;> ring

end OMA.P_mo_177134

open OMA.P_mo_177134

theorem OMA.solution : type_of% @OMA.S_mo_177134.main := by
  refine ⟨strictMono_of_hasDerivAt_pos p_deriv (fun x =>
    mul_pos (p_bounds x).1 (sub_pos.mpr (p_bounds x).2)), p_deriv, ?_, ?_, ?_, ?_, ?_⟩
  · intro e q z
    simp only [ham, mul_eq_zero, sub_eq_zero]
    tauto
  · intro e z hz
    exact strictMono_of_hasDerivAt_pos (fun x => (hz x).2.2)
      (fun x => mul_pos (hz x).1 (sub_pos.mpr (hz x).2.1))
  · intro e q z
    constructor
    · convert (((hasDerivAt_id q).const_sub z).mul_const z).mul_const (1 + e - z) using 1
      <;> (try rfl) <;> (try simp [ham]) <;> (try ring)
    · convert (((hasDerivAt_id z).sub_const q).mul (hasDerivAt_id z)).mul
        ((hasDerivAt_id z).const_sub (1 + e)) using 1
      <;> (try rfl) <;> (try simp [ham]) <;> (try ring)
  · intro t
    simp [shifted, bracket_eq]
  · let A : ℝ → ℝ := fun s => ∫ x, weight s x
    let M : ℝ → ℝ := fun s => (Real.exp s - 1) * A s
    have hm : M 0 = 0 := by simp [M]
    refine ⟨M, hm, ?_, ?_⟩
    · have ha : Tendsto A (𝓝[≠] 0) (𝓝 (1 / 3)) :=
        (weight_integral_zero ▸ weight_limit).mono_left nhdsWithin_le_nhds
      have he := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
      rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, hm]
      convert (he.mul ha) using 1
      · funext s
        simp only [slope_def_field, Real.exp_zero, sub_zero, M]
        ring
      · simp
    · intro s
      have ht := intervalIntegral_tendsto_integral (weight_integrable s)
        tendsto_neg_atTop_atBot (tendsto_id : Tendsto id atTop atTop)
      refine (ht.const_mul (Real.exp s - 1)).congr fun r => ?_
      simp_rw [shifted_eq]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
      simp
