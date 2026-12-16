import OMAStatements.S_mo_300231

open MeasureTheory ProbabilityTheory OMA.S_mo_300231

namespace OMA.P_mo_300231

private theorem at_atom {p : PUnit → Prop} (h : ∀ᵐ ω ∂P, p ω) : p PUnit.unit := by
  simpa [P, ae_dirac_eq] using h

private noncomputable def jump (x : H) : ℝ := by
  classical
  exact if x = 0 then 0 else 1

private theorem jump_along_line (e : H) (he : e ≠ 0) :
    ¬ ContinuousOn (fun t : ℝ => jump (t • e)) (Set.Icc 0 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousOn_iff.mp h 0 h0 (1 / 2) (by norm_num)
  let t : ℝ := min (δ / 2) 1
  have ht : 0 < t := lt_min (by linarith) zero_lt_one
  have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, min_le_right _ _⟩
  have hnear : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htne : t • e ≠ 0 := smul_ne_zero ht.ne' he
  have hdist := hclose t hmem hnear
  norm_num [jump, htne, Real.dist_eq] at hdist

theorem counterexample : type_of% @OMA.S_mo_300231.main := by
  classical
  have hP : IsProbabilityMeasure P := by
    unfold P
    infer_instance
  refine ⟨⟨HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)⟩, hP,
    ⟨fun _ _ => MeasurableSpace.measurableSet_top⟩, ⟨le_top⟩, 1, zero_lt_one, ?_⟩
  let e : H := lp.single 2 0 1
  have he : e ≠ 0 := by
    intro h
    have hcoord := congrArg (fun v : H => v 0) h
    norm_num [e, lp.single_apply_self, lp.coeFn_zero] at hcoord
  refine ⟨fun _ _ => 0, fun t _ => t • e, fun _ x _ => jump x,
    fun _ _ => e, fun _ _ _ => 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun _ _ => measurable_const,
      fun _ => continuousOn_const, ?_⟩
    intro s _ t _ _
    constructor
    · simp [P, gaussianReal_zero_var]
    · simp only [sub_self, MeasurableSpace.comap_const]
      unfold P
      exact indep_bot_left (F s)
  · intro t _ ω
    exact ⟨intervalIntegrable_const, by simp [intervalIntegral.integral_const]⟩
  · intro t _ x ω
    exact ⟨intervalIntegrable_const, by simp⟩
  · rintro ⟨Z, hZ, hcont⟩
    apply jump_along_line e he
    apply (at_atom hcont).congr
    intro t ht
    exact at_atom (hZ t ht)

end OMA.P_mo_300231

theorem OMA.solution : type_of% @OMA.S_mo_300231.main :=
  OMA.P_mo_300231.counterexample
