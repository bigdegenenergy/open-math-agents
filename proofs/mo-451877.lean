import OMAStatements.S_mo_451877

open OMA.S_mo_451877
open MeasureTheory InnerProductSpace Filter Topology

namespace OMA.P_mo_451877

lemma exp_bound (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) :
    r * Real.exp (-r ^ 2 / a) ≤ 1 + a := by
  have h₁ : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have h₂ : 1 + r ^ 2 ≤ (1 + a) * (1 + r ^ 2 / a) := by
    have he : a * (r ^ 2 / a) = r ^ 2 := by field_simp
    nlinarith [div_nonneg (sq_nonneg r) ha.le]
  have h₃ := Real.add_one_le_exp (r ^ 2 / a)
  have h₄ : r ≤ (1 + a) * Real.exp (r ^ 2 / a) :=
    h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  rw [neg_div, Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h₄

end OMA.P_mo_451877

open OMA.P_mo_451877

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro d μ hμ m σ hσ x
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := 2 * σ ^ 2
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hk (z y : E) : kernel d m σ z y =
      c * Real.exp (-‖y - m • z‖ ^ 2 / a) := rfl
  have hpos (z y : E) : 0 < kernel d m σ z y := by
    rw [hk]; positivity
  have hcont (y : E) : Continuous (fun z : E => kernel d m σ z y) := by
    simp only [hk]
    fun_prop
  have hki (y : E) : Integrable (fun z : E => kernel d m σ z y) μ := by
    apply Integrable.of_bound (hcont y).aestronglyMeasurable c
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (hpos z y).le, hk]
    exact mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))) 
  have hp : 0 < marginal d μ m σ x := by
    unfold marginal
    rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z x).le) (hki x)]
    have h : Function.support (fun z => kernel d m σ z x) = Set.univ :=
      Set.eq_univ_of_forall fun z => (hpos z x).ne'
    rw [h, measure_univ]
    simp
  refine ⟨hp, ?_⟩
  let D : E → E → (E →L[ℝ] ℝ) := fun y z =>
    kernel d m σ z y • ((-2 / a) • innerSL ℝ (y - m • z))
  have hd (y z : E) : HasFDerivAt (fun y => kernel d m σ z y) (D y z) y := by
    have h := ((hasFDerivAt_id y).sub_const (m • z)).norm_sq
    have hn := (h.const_mul (-a⁻¹)).exp.const_mul c
    have hf : (fun w : E => kernel d m σ z w) =
        (fun w : E => c * Real.exp (-a⁻¹ * ‖id w - m • z‖ ^ 2)) := by
      funext w
      rw [hk]
      congr 2
      simp [div_eq_mul_inv]
      ring
    have hD : D y z = c • Real.exp (-a⁻¹ * ‖id y - m • z‖ ^ 2) •
        (-a⁻¹) • (2 : ℕ) • (innerSL ℝ (id y - m • z)).comp (ContinuousLinearMap.id ℝ E) := by
      ext w
      simp [D, hk, div_eq_mul_inv, mul_comm]
      ring
    rw [hf, hD]
    exact hn
  have hdc (y : E) : Continuous (D y) := by
    unfold D
    apply (hcont y).smul
    exact Continuous.smul (f := fun _ : E => -2 / a) continuous_const
      ((innerSL ℝ).continuous.comp (by fun_prop))
  have hdb (y z : E) : ‖D y z‖ ≤ c * (2 / a) * (1 + a) := by
    simp only [D, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z y),
      innerSL_apply_norm, abs_div, abs_neg, abs_of_pos ha, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hk]
    calc
      c * Real.exp (-‖y - m • z‖ ^ 2 / a) * ((2 / a) * ‖y - m • z‖) =
          c * (2 / a) * (‖y - m • z‖ * Real.exp (-‖y - m • z‖ ^ 2 / a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_bound a _ ha (norm_nonneg _)) (by positivity)
  have hm : HasFDerivAt (marginal d μ m σ) (∫ z, D x z ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Set.univ) (bound := fun _ => c * (2 / a) * (1 + a))
    · exact Filter.univ_mem
    · exact Eventually.of_forall fun y => (hcont y).aestronglyMeasurable
    · exact hki x
    · exact (hdc x).aestronglyMeasurable
    · exact Eventually.of_forall fun z y _ => hdb y z
    · exact integrable_const _
    · exact Eventually.of_forall fun z y _ => hd y z
  let L : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  change L (fderiv ℝ (fun y => Real.log (marginal d μ m σ y)) x) = _
  rw [(hm.log hp.ne').fderiv]
  rw [map_smul, ← L.integral_comp_comm]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz := ((hd x z).log (hpos z x).ne').fderiv
  change (marginal d μ m σ x)⁻¹ • L (D x z) =
    (kernel d m σ z x / marginal d μ m σ x) • L (fderiv ℝ (fun y => Real.log (kernel d m σ z y)) x)
  rw [hz, map_smul, smul_smul]
  congr 1
  field_simp [(hpos z x).ne', hp.ne']
  simp [D, smul_smul, (hpos z x).ne']
