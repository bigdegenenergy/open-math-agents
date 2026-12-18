import OMAReductions.R_mo_352011_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_352011

theorem OMA.solution : OMA.R_mo_352011_R1.H4 := by
  intro A _ hsimple hpost H _ _ _ π hπ a
  have hbot : (⊥ : TwoSidedIdeal A) ≠ ⊤ := by
    obtain ⟨b, hb⟩ := hπ.1
    intro heq
    have hbmem : b ∈ (⊥ : TwoSidedIdeal A) := by rw [heq]; simp
    have hbzero : b = 0 := by simpa using hbmem
    exact hb (by simp [hbzero])
  have hclosed : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
    convert (isClosed_singleton : IsClosed ({0} : Set A)) using 1
    ext b
    simp
  obtain ⟨I, hI, hlt, hcompact⟩ := hpost ⊥ hclosed hbot
  have htop : I = ⊤ := (hsimple I hI).resolve_left (ne_of_gt hlt)
  apply hcompact H π hπ
  · intro b hb
    have hbzero : b = 0 := by simpa using hb
    simp [hbzero]
  · rw [htop]
    simp
