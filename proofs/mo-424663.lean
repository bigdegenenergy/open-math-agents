import OMAStatements.S_mo_424663

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_424663.main := by
  intro ψ hcont hmono hzero
  dsimp only
  let Ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ψ s
  change (∀ t : ℝ, 0 ≤ t → 0 ≤ Ψ t) ∧ MonotoneOn Ψ (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) Ψ ∧ (∀ t : ℝ, 0 ≤ t → Ψ t ≤ t * ψ t)
  have hint (a b : ℝ) : IntervalIntegrable ψ volume a b := hcont.intervalIntegrable a b
  have hnonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ψ s := hzero ▸ hmono hs
  have hderiv (t : ℝ) : HasDerivAt Ψ (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hdiff : Differentiable ℝ Ψ := fun t => (hderiv t).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact intervalIntegral.integral_nonneg ht (fun s hs => hnonneg s hs.1)
  · intro a ha b _ hab
    have hpos := intervalIntegral.integral_nonneg (μ := volume) (f := ψ) hab
      (fun s hs => hnonneg s (le_trans ha hs.1))
    have hadd : Ψ a + (∫ s in a..b, ψ s) = Ψ b :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    linarith
  · apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro a _ b _ hab
    rw [(hderiv a).deriv, (hderiv b).deriv]
    exact hmono hab
  · intro t ht
    calc
      Ψ t ≤ ∫ _s in (0 : ℝ)..t, ψ t :=
        intervalIntegral.integral_mono_on ht (hint 0 t)
          (continuous_const.intervalIntegrable 0 t) (fun s hs => hmono hs.2)
      _ = t * ψ t := by simp
