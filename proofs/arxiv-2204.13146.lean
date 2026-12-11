import OMAStatements.S_arxiv_2204_13146

open OMA.S_arxiv_2204_13146

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13146.main := by
  intro V _ _ _ N₁ N₂ h _ _
  have commute_apply (v : V) : N₁ (N₂ v) = N₂ (N₁ v) :=
    DFunLike.congr_fun h.eq v
  constructor
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change N₂ (N₁ v) - N₁ (N₂ v) = 0
    exact sub_eq_zero.mpr (commute_apply v).symm
  · intro y
    obtain ⟨v, hv⟩ := y.property
    refine ⟨(N₁.rangeRestrict v, 0), ?_⟩
    apply Subtype.ext
    change N₂ (N₁ v) - N₁ 0 = (y : V)
    rw [map_zero, sub_zero, ← commute_apply v]
    exact hv
