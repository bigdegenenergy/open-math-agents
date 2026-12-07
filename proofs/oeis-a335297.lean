import OMAStatements.S_oeis_a335297

open OMA.S_oeis_a335297

theorem OMA.solution : type_of% @OMA.S_oeis_a335297.main := by
  intro n m _ hm hr
  have hn : a (n + 1) ≠ 0 := by omega
  have hrec : IsRecord (a (n + 1)) := Nat.nth_mem_of_ne_zero hn
  have hp (k : ℕ) : 0 ≤ ratio k := by
    unfold ratio
    positivity
  have hpos : 0 < ratio (a (n + 1)) :=
    lt_of_le_of_lt (hp (a (n + 1) + 1)) (hrec.2 _ (by omega))
  by_contra h
  have he : halfGaps m = ∅ := by
    ext g
    constructor
    · rintro ⟨p, q, hpair, _⟩
      exact (h ⟨p, q, hpair⟩).elim
    · simp
  have hz : ratio m = 0 := by
    simp [ratio, d, he, Nat.sInf_empty]
  exact (not_lt_of_ge hr) (by rwa [hz])
