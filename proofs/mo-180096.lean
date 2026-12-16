import OMAStatements.S_mo_180096

open OMA.S_mo_180096 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨hunit, hnat, htensor⟩
    constructor
    · intro i s hs
      simpa only [hunit] using hnat D.unit i s hs (D.eps 1)
    · intro i j h v
      obtain ⟨e, he, heval⟩ := D.eval i j
      have heq := hnat _ _ e he (D.times (D.hom i j) i (h ⊗ₜ[R] v))
      rw [htensor] at heq
      simpa only [heval] using heq.symm
  · rintro ⟨hfix, hhom⟩
    have hnat : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f →
        ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, hs, hread⟩ := D.sectionOf i j f hf
      have heq := hhom i j (s (D.eps 1)) v
      simpa only [hfix _ s hs, hread] using heq.symm
    refine ⟨?_, hnat, ?_⟩
    · obtain ⟨s, hs, hvalue⟩ := D.identitySection
      simpa only [hvalue] using hfix D.unit s hs
    · intro i j v w
      obtain ⟨c, hc, hcurry⟩ := D.curry i j
      have heq := hhom j (D.prod i j) (c v) w
      rw [hnat _ _ c hc v] at heq
      simpa only [hcurry] using heq.symm
