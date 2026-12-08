import OMAStatements.S_mo_161039

open OMA.S_mo_161039
open MeasureTheory Set Metric
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  classical
  intro n hn m σ hσ S hS
  let E := EuclideanSpace ℝ (Fin n)
  let U := sphere (0 : E) 1
  let R := Ioi (0 : ℝ)
  let X := ({0}ᶜ : Set E)
  let e := homeomorphUnitSphereProd E
  let a : ℝ := (2 * Real.pi * σ) ^ (-(n : ℝ) / 2)
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (a * Real.exp (-‖x - m‖ ^ 2 / (2 * σ)))
  let k : ℝ≥0∞ := ENNReal.ofReal (a * Real.exp (-‖m‖ ^ 2 / (2 * σ)))
  let g : U → ℝ → ℝ≥0∞ := fun u r => ENNReal.ofReal
    (r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * inner ℝ m (u : E)) / (2 * σ)))
  let F : U × R → ℝ≥0∞ := fun z => f (z.2.1 • (z.1 : E))
  let B : Set (U × R) := S ×ˢ univ
  have hX : MeasurableSet X := (measurableSet_singleton _).compl
  have hB : MeasurableSet B := hS.prod MeasurableSet.univ
  have he : Measurable e := e.measurable
  have hA : {x : E | x ≠ 0 ∧ ∃ u ∈ S, (u : E) = ‖x‖⁻¹ • x} =
      Subtype.val '' (e ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨hx, u, hu, hux⟩
      let y : X := ⟨x, by simpa [X] using hx⟩
      refine ⟨y, ?_, rfl⟩
      have hfst : (e y).1 = u := by
        apply Subtype.ext
        change ((e y).1 : E) = (u : E)
        rw [homeomorphUnitSphereProd_apply_fst_coe]
        exact hux.symm
      change (e y).1 ∈ S ∧ (e y).2 ∈ (univ : Set R)
      simp [hfst, hu]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by exact y.property, (e y).1, hy.1, ?_⟩
      exact homeomorphUnitSphereProd_apply_fst_coe E y
  have hF : Measurable F := by
    dsimp [F, f]
    fun_prop
  have heF (x : X) : F (e x) = f (x : E) := by
    change f ((e x).2.1 • ((e x).1 : E)) = f (x : E)
    rw [← homeomorphUnitSphereProd_symm_apply_coe, e.symm_apply_apply]
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  rw [hd] at hp
  change (volume.withDensity f) {x : E | x ≠ 0 ∧ ∃ u ∈ S, (u : E) = ‖x‖⁻¹ • x} =
    ∫⁻ u in S, k * (∫⁻ r in Ioi (0 : ℝ), g u r) ∂(volume : Measure E).toSphere
  rw [hA, withDensity_apply _ ((MeasurableEmbedding.subtype_coe hX).measurableSet_image' (he hB)),
    ← setLIntegral_subtype hX]
  calc
    _ = ∫⁻ x in e ⁻¹' B, F (e x) ∂((volume : Measure E).comap Subtype.val) := by
      apply lintegral_congr
      intro x
      exact (heF x).symm
    _ = ∫⁻ z in B, F z ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
      exact hp.setLIntegral_comp_preimage hB hF
    _ = ∫⁻ u in S, ∫⁻ r : R, F (u, r) ∂Measure.volumeIoiPow (n - 1) ∂(volume : Measure E).toSphere := by
      unfold B
      rw [setLIntegral_prod F hF.aemeasurable]
      simp only [Measure.restrict_univ]
      rfl
    _ = _ := by
      apply lintegral_congr
      intro u
      have hrm : Measurable (fun r : R => ENNReal.ofReal (r.1 ^ (n - 1))) := by fun_prop
      have hfm : Measurable (fun r : R => F (u, r)) := by
        exact hF.comp (by fun_prop)
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hrm hfm,
        ← lintegral_subtype_comap measurableSet_Ioi (g u)]
      have hgm : Measurable (fun r : R => g u r.1) := by
        dsimp [g]
        fun_prop
      rw [← lintegral_const_mul k hgm]
      apply lintegral_congr
      intro r
      have hr : 0 ≤ r.1 := r.property.le
      have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have ha : 0 ≤ a := by
        dsimp [a]
        positivity
      change ENNReal.ofReal (r.1 ^ (n - 1)) *
        ENNReal.ofReal (a * Real.exp (-‖r.1 • (u : E) - m‖ ^ 2 / (2 * σ))) =
        ENNReal.ofReal (a * Real.exp (-‖m‖ ^ 2 / (2 * σ))) *
        ENNReal.ofReal (r.1 ^ (n - 1) * Real.exp (-(r.1 ^ 2 - 2 * r.1 * inner ℝ m (u : E)) / (2 * σ)))
      rw [← ENNReal.ofReal_mul (pow_nonneg hr _), ← ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_pos _).le)]
      congr 1
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one,
        real_inner_smul_left, real_inner_comm m (u : E)]
      have hex : -(r.1 ^ 2 - 2 * (r.1 * inner ℝ m (u : E)) + ‖m‖ ^ 2) / (2 * σ) =
          -‖m‖ ^ 2 / (2 * σ) + -(r.1 ^ 2 - 2 * r.1 * inner ℝ m (u : E)) / (2 * σ) := by
        ring
      rw [hex, Real.exp_add]
      ring
