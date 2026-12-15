import OMAStatements.S_mo_119668

open MeasureTheory
open scoped InnerProductSpace
open OMA.S_mo_119668

namespace OMA.P_mo_119668

variable {n : ℕ}

lemma apply_ne_zero (A : SPD n) {v : E n} (hv : v ≠ 0) : A.val v ≠ 0 := by
  intro h
  simpa [h] using A.property.2 v hv

lemma apply_injective (A : SPD n) : Function.Injective A.val := by
  intro u v h
  by_contra huv
  exact apply_ne_zero A (sub_ne_zero.mpr huv) (by rw [map_sub, h, sub_self])

lemma scaledImage_injective (A : SPD n) {x : E n} (hx : x ≠ 0) :
    Function.Injective (scaledImage A x) := by
  intro u v huv
  apply apply_injective A
  exact smul_right_injective (E n) (inv_ne_zero (norm_ne_zero_iff.mpr (apply_ne_zero A hx))) huv

lemma scaledImage_smul (A : SPD n) (x v : E n) (c : ℝ) :
    scaledImage A x (c • v) = c • scaledImage A x v := by
  simp only [scaledImage, map_smul, smul_smul, mul_comm]

lemma projectedImage_add (A : SPD n) (x u v : E n) :
    projectedImage A x (u + v) = projectedImage A x u + projectedImage A x v := by
  unfold projectedImage
  have h : scaledImage A x (u + v) = scaledImage A x u + scaledImage A x v := by
    simp only [scaledImage, map_add, smul_add]
  rw [h, inner_add_right, add_smul]
  abel

lemma kernel_zero (A : SPD n) (x : E n) : kernel A x 0 = 0 := by
  simp [kernel, projectedImage, scaledImage]

lemma kernel_smul (A : SPD n) (x v : E n) (c : ℝ) :
    kernel A x (c • v) = |c| * kernel A x v := by
  unfold kernel projectedImage
  rw [scaledImage_smul, real_inner_smul_right, ← smul_smul c, ← smul_sub, norm_smul, Real.norm_eq_abs]

lemma kernel_add_le (A : SPD n) (x u v : E n) :
    kernel A x (u + v) ≤ kernel A x u + kernel A x v := by
  simpa only [kernel, projectedImage_add] using norm_add_le (projectedImage A x u) (projectedImage A x v)

lemma kernel_pos (A : SPD n) {x v : E n} (hx : ‖x‖ = 1) (ht : ⟪x, v⟫_ℝ = 0)
    (hv : v ≠ 0) : 0 < kernel A x v := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  apply norm_pos_iff.mpr
  intro h
  let c := ⟪scaledImage A x x, scaledImage A x v⟫_ℝ
  have hcollinear : v = c • x := by
    apply scaledImage_injective A hx0
    rw [scaledImage_smul]
    exact sub_eq_zero.mp h
  have hc : c = 0 := by
    rw [hcollinear, real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at ht
    simpa using ht
  exact hv (by simp [hcollinear, hc])

lemma rayRepresentative_measurable : Measurable (rayRepresentative : SPD n → SPD n) := by
  unfold rayRepresentative
  apply Measurable.subtype_mk
  fun_prop

lemma kernel_measurable (x v : E n) :
    Measurable (fun A : SPD n => kernel A x v) := by
  unfold kernel projectedImage scaledImage
  fun_prop

lemma kernel_eq_angularKernel (A : SPD n) {x : E n} (hx : x ≠ 0) (v : E n) :
    kernel A x v = angularKernel A x v := by
  have hAx : 0 < ‖A.val x‖ := norm_pos_iff.mpr (apply_ne_zero A hx)
  let u := scaledImage A x x
  let w := scaledImage A x v
  have hu : ‖u‖ = 1 := by simp [u, scaledImage, norm_smul, hAx.ne']
  have hw : ‖w‖ = ‖A.val v‖ / ‖A.val x‖ := by
    simp [w, scaledImage, norm_smul, div_eq_mul_inv, mul_comm]
  have hangle : InnerProductGeometry.angle u w = InnerProductGeometry.angle (A.val x) (A.val v) := by
    unfold u w scaledImage
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hAx),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hAx)]
  unfold angularKernel
  rw [← hw, ← hangle, abs_of_nonneg (InnerProductGeometry.sin_angle_nonneg u w), mul_comm,
    ← one_mul ‖w‖, ← hu, InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  change ‖w - ⟪u, w⟫_ℝ • u‖ =
    √(⟪u, u⟫_ℝ * ⟪w, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪u, w⟫_ℝ)
  have hsq : ‖w - ⟪u, w⟫_ℝ • u‖ ^ 2 =
      ⟪u, u⟫_ℝ * ⟪w, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪u, w⟫_ℝ := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [real_inner_self_eq_norm_sq, hu]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma kernel_rayRepresentative (A : SPD n) {x : E n} (hx : x ≠ 0) (v : E n) :
    kernel (rayRepresentative A) x v = kernel A x v := by
  have hAx := norm_ne_zero_iff.mpr (apply_ne_zero A hx)
  have hA : A.val ≠ 0 := by
    intro h
    exact apply_ne_zero A hx (by simp [h])
  let c : ℝ := ‖A.val‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hA)
  have himage (w : E n) : scaledImage (rayRepresentative A) x w = scaledImage A x w := by
    change ‖c • A.val x‖⁻¹ • (c • A.val w) = ‖A.val x‖⁻¹ • A.val w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp [hc.ne', hAx]
  simp only [kernel, projectedImage, himage]

lemma integrable_kernel (μ : Measure (SPD n)) {x : E n} (hx : ‖x‖ = 1)
    (hr : Integrable (fun A => ratio A x) μ) (v : E n) :
    Integrable (fun A => kernel A x v) μ := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  refine (hr.const_mul (2 * ‖v‖)).mono' (kernel_measurable x v).aestronglyMeasurable ?_
  filter_upwards [] with A
  have hAx : 0 < ‖A.val x‖ := norm_pos_iff.mpr (apply_ne_zero A hx0)
  let u := scaledImage A x x
  let w := scaledImage A x v
  have hu : ‖u‖ = 1 := by
    simp [u, scaledImage, norm_smul, hAx.ne']
  have hw : ‖w‖ ≤ ratio A x * ‖v‖ := by
    rw [show ‖w‖ = ‖A.val x‖⁻¹ * ‖A.val v‖ by
      simp [w, scaledImage, norm_smul]]
    calc
      _ ≤ ‖A.val x‖⁻¹ * (‖A.val‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (A.val.le_opNorm v) (inv_pos.mpr hAx).le
      _ = _ := by unfold ratio; rw [div_eq_mul_inv]; ring
  have hp : ‖⟪u, w⟫_ℝ • u‖ ≤ ‖w‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, hu, mul_one, one_mul] using abs_real_inner_le_norm u w
  calc
    ‖kernel A x v‖ = ‖w - ⟪u, w⟫_ℝ • u‖ := Real.norm_of_nonneg (norm_nonneg _)
    _ ≤ ‖w‖ + ‖⟪u, w⟫_ℝ • u‖ := norm_sub_le _ _
    _ ≤ ‖w‖ + ‖w‖ := add_le_add_right hp _
    _ ≤ ratio A x * ‖v‖ + ratio A x * ‖v‖ := add_le_add hw hw
    _ = 2 * ‖v‖ * ratio A x := by ring

lemma map_kernel_integrable (μ : Measure (SPD n)) {x : E n} (hx : x ≠ 0) (v : E n)
    (h : Integrable (fun A => kernel A x v) μ) :
    Integrable (fun A => kernel A x v) (Measure.map rayRepresentative μ) := by
  apply (integrable_map_measure (kernel_measurable x v).aestronglyMeasurable
    rayRepresentative_measurable.aemeasurable).mpr
  have heq : (fun A => kernel A x v) ∘ rayRepresentative = fun A => kernel A x v :=
    funext fun A => kernel_rayRepresentative A hx v
  rw [heq]
  exact h

lemma integral_kernel_map (μ : Measure (SPD n)) {x : E n} (hx : x ≠ 0) (v : E n) :
    (∫ A, kernel A x v ∂Measure.map rayRepresentative μ) = ∫ A, kernel A x v ∂μ := by
  rw [integral_map rayRepresentative_measurable.aemeasurable (kernel_measurable x v).aestronglyMeasurable]
  simp only [kernel_rayRepresentative _ hx]

lemma integral_kernel_norm (μ : Measure (SPD n)) (hμ : μ ≠ 0) {x : E n} (hx : ‖x‖ = 1)
    (hi : ∀ v, Integrable (fun A => kernel A x v) μ) :
    IsTangentNorm x (fun v => ∫ A, kernel A x v ∂μ) := by
  refine ⟨by simp only [kernel_zero, integral_zero], ?_, ?_, ?_⟩
  · intro v ht hv
    have hpos (A : SPD n) : 0 < kernel A x v := kernel_pos A hx ht hv
    rw [integral_pos_iff_support_of_nonneg (fun A => (hpos A).le) (hi v)]
    have hs : Function.support (fun A => kernel A x v) = Set.univ :=
      Set.eq_univ_of_forall fun A => (hpos A).ne'
    simp [hs, hμ]
  · intro c v _
    simp only [kernel_smul, integral_const_mul]
  · intro u v _ _
    rw [← integral_add (hi u) (hi v)]
    exact integral_mono (hi (u + v)) ((hi u).add (hi v)) (fun A => kernel_add_le A x u v)

end OMA.P_mo_119668

open OMA.P_mo_119668

theorem OMA.solution : type_of% @OMA.S_mo_119668.main := by
  intro n positive negative _ _ hdom hne hpos hneg x hx
  let p := Measure.map rayRepresentative positive
  let q := Measure.map rayRepresentative negative
  let ρ := p - q
  have hρ : ρ + q = p := Measure.sub_add_cancel_of_le hdom
  have hρ0 : ρ ≠ 0 := by
    intro h
    apply hne
    simpa [h] using hρ
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hp (v : E n) : Integrable (fun A => kernel A x v) p :=
    map_kernel_integrable positive hx0 v (integrable_kernel positive hx (hpos x hx) v)
  have hq (v : E n) : Integrable (fun A => kernel A x v) q :=
    map_kernel_integrable negative hx0 v (integrable_kernel negative hx (hneg x hx) v)
  have hi (v : E n) : Integrable (fun A => kernel A x v) ρ := by
    apply (hp v).mono_measure
    rw [← hρ]
    exact Measure.le_add_right le_rfl
  have heq : lagrangian positive negative x = fun v => ∫ A, kernel A x v ∂ρ := by
    funext v
    have h : (∫ A, kernel A x v ∂p) =
        (∫ A, kernel A x v ∂ρ) + ∫ A, kernel A x v ∂q := by
      rw [← hρ, integral_add_measure (hi v) (hq v)]
    rw [integral_kernel_map positive hx0 v, integral_kernel_map negative hx0 v] at h
    unfold lagrangian
    simp_rw [← kernel_eq_angularKernel _ hx0]
    exact sub_eq_of_eq_add h
  rw [heq]
  exact integral_kernel_norm ρ hρ0 hx hi
