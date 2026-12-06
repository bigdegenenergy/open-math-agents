import OMAStatements.S_mo_250911

open OMA.S_mo_250911 MeasureTheory
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro d N f φ hf hφ hsym _
  have hemp : Measurable (empirical (N := N) φ) := by
    unfold empirical
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum Finset.univ fun i _ => hφ.comp (measurable_pi_apply i)
  rw [lintegral_withDensity_eq_lintegral_mul (configMeasure d N) hf hemp]
  simp only [Pi.mul_apply]
  have h1 :
      ∫⁻ ω, f ω * empirical φ ω ∂configMeasure d N =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i : Fin (N + 1), ∫⁻ ω, f ω * φ (ω i) ∂configMeasure d N := by
    have hfun :
        (fun ω => f ω * empirical φ ω) =
        (fun ω => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1), f ω * φ (ω i)) := by
      ext ω
      simp only [empirical]
      rw [mul_left_comm, Finset.mul_sum]
    have hmi : ∀ i : Fin (N + 1), Measurable (fun ω : Config d N => f ω * φ (ω i)) :=
      fun i => hf.fun_mul (hφ.comp (measurable_pi_apply i))
    rw [hfun, lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ => hmi i)]
    congr 1
    exact lintegral_finsetSum Finset.univ fun i _ => hmi i
  rw [h1]
  have hsym_int : ∀ i : Fin (N + 1),
      ∫⁻ ω, f ω * φ (ω i) ∂configMeasure d N =
      ∫⁻ ω, f ω * φ (ω 0) ∂configMeasure d N := by
    intro i
    let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 i
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => Phase d) σ
    have hmp : MeasurePreserving e (configMeasure d N) (configMeasure d N) :=
      measurePreserving_piCongrLeft (fun _ : Fin (N + 1) => (volume : Measure (Phase d))) σ
    rw [MeasurePreserving.lintegral_map_equiv (fun ω => f ω * φ (ω 0)) e hmp]
    congr 1
    ext ω
    have heω : e ω = ω ∘ σ := by
      funext j
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      simp [σ]
    rw [heω, hsym σ ω]
    simp [σ]
  simp_rw [hsym_int]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hne0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hneTop : ((N + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (N + 1)
  rw [ENNReal.inv_mul_cancel hne0 hneTop, one_mul]
  let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Phase d) 0).symm
  have hmp0 : MeasurePreserving e0
      ((volume : Measure (Phase d)).prod
        (Measure.pi (fun _ : Fin N => (volume : Measure (Phase d)))))
      (configMeasure d N) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => (volume : Measure (Phase d))) 0).symm
  rw [MeasurePreserving.lintegral_map_equiv (fun ω => f ω * φ (ω 0)) e0 hmp0]
  have hmeas0 : Measurable (fun p : Phase d × (Fin N → Phase d) => f (e0 p) * φ (e0 p 0)) :=
    (hf.comp e0.measurable).mul (hφ.comp ((measurable_pi_apply 0).comp e0.measurable))
  rw [lintegral_prod _ hmeas0.aemeasurable]
  congr 1
  ext z
  have hcons : ∀ rest : Fin N → Phase d, e0 (z, rest) = Fin.cons z rest := by
    intro rest
    change Fin.insertNth (α := fun _ : Fin (N + 1) => Phase d) 0 z rest = Fin.cons z rest
    exact Fin.insertNth_zero (α := fun _ : Fin (N + 1) => Phase d) z rest
  simp_rw [hcons, Fin.cons_zero]
  have hcomm :
      (fun rest => f (Fin.cons z rest) * φ z) =
      (fun rest => φ z * f (Fin.cons z rest)) := by
    ext rest
    exact mul_comm _ _
  have hmeas_rest : Measurable (fun rest : Fin N → Phase d => f (Fin.cons z rest)) := by
    have h : Measurable (fun rest : Fin N → Phase d => f (e0 (z, rest))) :=
      hf.comp (e0.measurable.comp measurable_prodMk_left)
    simpa only [hcons] using h
  rw [hcomm, lintegral_const_mul _ hmeas_rest]
  rfl
