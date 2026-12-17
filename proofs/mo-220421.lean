import OMAStatements.S_mo_220421

open OMA.S_mo_220421

theorem OMA.solution : type_of% @OMA.S_mo_220421.main := by
  refine ⟨fun _ z => Matrix.det_vandermonde z, ?_, ?_⟩
  · intro n z hz
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  · intro G _ f hf g h
    simpa [mul_assoc] using hf g (h * g)
