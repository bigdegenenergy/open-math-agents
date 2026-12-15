import OMAReductions.R_mo_379199_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_379199_R1.H1 := by
  intro K _ n _
  refine ⟨Matrix.traceLinearMap (Fin n) K K, ?_, ?_⟩
  · intro X Y
    exact Matrix.trace_mul_comm X Y
  · intro X h
    ext i j
    -- Left multiplication by the (j,i) matrix unit detects entry (i,j).
    simpa [Matrix.traceLinearMap, Matrix.trace_single_mul] using
      h (Matrix.single j i (1 : K))
