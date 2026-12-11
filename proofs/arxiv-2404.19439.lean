import OMAStatements.S_arxiv_2404_19439

open OMA.S_arxiv_2404_19439

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19439.main := by
  intro a b
  constructor
  · rintro ⟨_, _, ⟨p, hp⟩, ⟨q, hq⟩⟩
    let x : ℤ := p + 4 * q
    refine ⟨x, -2 * x - q, ?_, ?_⟩
    · dsimp [x]
      push_cast
      linear_combination -hp - 6 * hq
    · dsimp [x]
      push_cast
      linear_combination -3 * hp - 12 * hq
  · rintro ⟨x, y, ha, hb⟩
    refine ⟨⟨-3 * x, ?_⟩, ⟨3 * x + 3 * y, ?_⟩, ⟨9 * x + 4 * y, ?_⟩,
      ⟨-2 * x - y, ?_⟩⟩
    · rw [hb]
      push_cast
      ring
    all_goals
      rw [ha, hb]
      push_cast
      ring
