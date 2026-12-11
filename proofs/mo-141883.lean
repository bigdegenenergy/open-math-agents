import OMAStatements.S_mo_141883

open OMA.S_mo_141883

theorem OMA.solution : type_of% @OMA.S_mo_141883.main := by
  by_cases h : ∃ c : ℝ, 4 / 3 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 ∧
        c * Real.logb 2 n ≤ (G.girth : ℝ)
  · exact Or.inl h
  · refine Or.inr ⟨3 / 2, by norm_num, ?_⟩
    by_contra! hN
    apply h
    refine ⟨3 / 2, by norm_num, fun N => ?_⟩
    obtain ⟨n, hn, G, hG, hlt⟩ := hN N
    exact ⟨n, hn, G, hG, le_of_lt hlt⟩
