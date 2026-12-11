import OMAStatements.S_mo_483823

open OMA.S_mo_483823
open Distribution TemperedDistribution LineDeriv
open scoped SchwartzMap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483823.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 1)
  let a : E := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := by simp [a, E]
  let T : 𝓢'(E, ℂ) := ∂_{a} (TemperedDistribution.delta a)
  have hT : dsupport T ⊆ Metric.sphere 0 1 := by
    change dsupport (∂_{a} (TemperedDistribution.delta a) : 𝓢'(E, ℂ)) ⊆ _
    apply (Distribution.TemperedDistribution.dsupport_lineDerivOp_subset a).trans
    rw [Distribution.TemperedDistribution.dsupport_delta]
    rintro x rfl
    simpa using ha
  let g : E → ℂ := fun x ↦ ((‖x‖ ^ 2 - 1 : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by
    exact Function.Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_norm_sq E).sub (Function.HasTemperateGrowth.const 1))
  have hg0 : g a = 0 := by simp [g, ha]
  obtain ⟨u, -, hu, hus, -, hua⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Filter.univ_mem (f := nhds a))
  let φ : 𝓢(E, ℂ) :=
    (hu.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hus)
  have hφ : φ a = 1 := by
    change (u a : ℂ) = 1
    simp [hua]
  have hdg : HasFDerivAt g (Complex.ofRealCLM.comp (2 • innerSL ℝ a)) a := by
    exact Complex.ofRealCLM.hasFDerivAt.comp a
      ((hasStrictFDerivAt_norm_sq a).hasFDerivAt.sub_const 1)
  have hf : ⇑(SchwartzMap.smulLeftCLM ℂ g φ) = g * ⇑φ := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    rfl
  have hzero : smulLeftCLM ℂ g T = 0 := h 1 (by decide) T hT
  have hev := congrArg (fun S : 𝓢'(E, ℂ) ↦ S φ) hzero
  have hprod := (hdg.mul (φ.differentiable a).hasFDerivAt).fderiv
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, T,
    TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.delta_apply,
    SchwartzMap.neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv] at hev
  change -fderiv ℝ (⇑(SchwartzMap.smulLeftCLM ℂ g φ)) a a = (0 : ℂ) at hev
  rw [hf, hprod] at hev
  simp [hg0, hφ, real_inner_self_eq_norm_sq, ha] at hev
