import OMAStatements.S_arxiv_2005_01534

open OMA.S_arxiv_2005_01534

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_01534.main := by
  constructor
  · intro a b x y z t
    unfold pencil
    ring
  · intro x y z t _
    constructor
    · intro h
      have hx4 : x ^ 4 = 0 := by simpa [pencil] using h 1 0
      have hx : x = 0 := by
        by_contra hn
        exact pow_ne_zero 4 hn hx4
      have hcoord : (y = 0 ∨ z = 0) ∨ t = 0 := by
        simpa [pencil, hx, mul_eq_zero] using h 0 1
      rcases hcoord with (hy | hz) | ht
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨hx, hz⟩)
      · exact Or.inr (Or.inr ⟨hx, ht⟩)
    · rintro (⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hx, ht⟩) a b <;> simp [pencil, *]
