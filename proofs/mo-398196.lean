import OMAStatements.S_mo_398196

open OMA.S_mo_398196
open scoped ContDiff

namespace OMA.P_mo_398196

noncomputable def coordinates : Base →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![LinearMap.fst ℝ ℝ (ℝ × ℝ),
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))]

noncomputable def area (a b : Base) : ℝ :=
  a.1 * b.2.1 - a.2.1 * b.1

noncomputable def areaLinear : Base [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap coordinates

lemma areaLinear_apply (v : Fin 2 → Base) : areaLinear v = area (v 0) (v 1) := by
  change Matrix.det (Matrix.of (fun i => coordinates (v i))) = _
  rw [Matrix.det_fin_two]
  rfl

noncomputable def areaContinuous : Base [⋀^Fin 2]→L[ℝ] ℝ :=
  { areaLinear with
    cont := by
      change Continuous (fun v => areaLinear v)
      simp only [areaLinear_apply, area]
      fun_prop }

noncomputable def form : TwoForm := fun _ =>
  areaContinuous.compContinuousLinearMap (ContinuousLinearMap.fst ℝ Base Base) -
  areaContinuous.compContinuousLinearMap (ContinuousLinearMap.snd ℝ Base Base)

lemma form_apply (p : Arrow) (v : Fin 2 → Arrow) :
    form p v = area (v 0).1 (v 1).1 - area (v 0).2 (v 1).2 := by
  change areaLinear (fun i => (v i).1) - areaLinear (fun i => (v i).2) = _
  simp only [areaLinear_apply]

lemma form_pair (p a b : Arrow) :
    form p ![a, b] = area a.1 b.1 - area a.2 b.2 := by
  simp only [form_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma area_zero_left (b : Base) : area 0 b = 0 := by
  simp [area]

lemma area_zero_right (a : Base) : area a 0 = 0 := by
  simp [area]

end OMA.P_mo_398196

open OMA.P_mo_398196

theorem OMA.solution : type_of% @OMA.S_mo_398196.main := by
  refine ⟨form, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const
  · intro p
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun _ : Arrow => form 0) p) = 0
    rw [fderiv_const_apply]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · intro x y z v
    simp only [form_apply]
    ring
  · intro x a
    simp only [InKernel, form_pair, area_zero_left, sub_zero]
    constructor
    · intro h w
      rw [h (w.1, 0), h (w.2, 0), sub_self]
    · intro h w
      simpa only [area_zero_right, sub_zero] using h (w.1, 0)
  · refine ⟨0, ![((1, 0, 0), 0), ((0, 1, 0), 0)], ?_⟩
    norm_num [form_pair, area]
  · refine ⟨0, ((0, 0, 1), 0), ?_, ?_⟩
    · intro h
      have h' := congrArg (fun v : Arrow => v.1.2.2) h
      norm_num at h'
    · intro w
      simp [form_pair, area]
