import OMAStatements.S_mo_380999

open OMA.S_mo_380999

theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A h
  have hA (q : ℚ) : IsGδ (A q) := by
    simpa only [Set.biUnion_singleton] using h {q} isCompact_singleton
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  refine ⟨⟨fun n => A (f n), fun n => hA (f n), ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨n, rfl⟩ := hf q
      exact ⟨n, hq⟩
    · rintro ⟨n, hn⟩
      exact ⟨f n, hn⟩
  · exact MeasurableSet.iUnion fun q => (hA q).measurableSet
