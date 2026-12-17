import OMAReductions.R_mo_323537_R2

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_323537_R2.H1 := by
  intro E _ _ _
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  let n := Module.finrank ℝ E
  have h : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    finrank_euclideanSpace_fin.symm
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq h
  exact ⟨n, ⟨⟨e.toEquiv, e.toContinuousLinearMap.uniformContinuous,
    e.symm.toContinuousLinearMap.uniformContinuous⟩⟩⟩
