import OMAReductions.R_mo_491880_R2

-- Credit: @bigdegenenergy

open Set MeasureTheory

theorem OMA.solution : OMA.R_mo_491880_R2.H1 := by
  intro A hOpen hConv hDirac
  let E (q : ℚ) : Set ℝ := {x | (x, (q : ℝ)) ∈ A}
  have hE (q : ℚ) : MeasurableSet (E q) := by
    have hpre : E q =
        (fun x : ℝ => Measure.dirac (q : ℝ) {y : ℝ | (x, y) ∈ A}) ⁻¹' {0}ᶜ := by
      ext x
      change (x, (q : ℝ)) ∈ A ↔ ¬ Measure.dirac (q : ℝ) {y : ℝ | (x, y) ∈ A} = 0
      rw [dirac_eq_zero_iff_not_mem (hOpen x).measurableSet]
      exact not_not.symm
    rw [hpre]
    exact hDirac q (measurableSet_singleton _).compl
  have hcover : A = ⋃ p : ℚ, ⋃ q : ℚ, (E p ∩ E q) ×ˢ Ioo (p : ℝ) (q : ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_inter_iff, mem_Ioo]
    constructor
    · intro hxy
      have hy : y ∈ {t : ℝ | (x, t) ∈ A} := hxy
      obtain ⟨l, u, hyI, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp ((hOpen x).mem_nhds hy)
      obtain ⟨p, hlp, hpy⟩ := exists_rat_btwn hyI.1
      obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hyI.2
      exact ⟨p, q, ⟨hsub ⟨hlp, hpy.trans hyI.2⟩, hsub ⟨hyI.1.trans hyq, hqu⟩⟩, hpy, hyq⟩
    · rintro ⟨p, q, ⟨hp, hq⟩, hpy, hyq⟩
      exact (hConv x).ordConnected.out hp hq ⟨hpy.le, hyq.le⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    ((hE p).inter (hE q)).prod measurableSet_Ioo
