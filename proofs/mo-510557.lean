import OMAStatements.S_mo_510557

open OMA.S_mo_510557

theorem OMA.solution : type_of% @OMA.S_mo_510557.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V inst g K hsymm hnondeg hinv hanti
    constructor
    · intro u v
      calc
        g (K u) v = -g u (K v) := by simpa only [hinv] using hanti u (K v)
        _ = -g (K v) u := by rw [hsymm u (K v)]
    · intro u hu
      have hKu : K u = 0 := hnondeg (K u) hu
      simpa only [hinv, map_zero] using congrArg (fun x => K x) hKu
  · decide +kernel
  · intro Ω inst isForm d int6 hmul hleib hstokes hexact ω hω hclosed
    obtain ⟨α, hα, hdα⟩ := hexact ω hω hclosed
    have hη : isForm 5 (α * (ω * ω)) := hmul hα (hmul hω hω)
    have hωsq : d (ω * ω) = 0 := by
      simpa [hclosed] using hleib (β := ω) hω
    have hdη : d (α * (ω * ω)) = ω * ω * ω := by
      simpa [hdα, hωsq, mul_assoc] using hleib (β := ω * ω) hα
    have hzero : int6 (ω * ω * ω) = 0 := hdη ▸ hstokes _ hη
    exact ⟨hzero, by simp [hzero]⟩
