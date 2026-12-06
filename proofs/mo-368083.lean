import OMAStatements.S_mo_368083

open OMA.S_mo_368083

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368083.main) := by
  intro h
  have hm : InteriorMinimal ((4 : ℤ), (1 : ℤ)) := by
    refine ⟨by simp [Interior], ?_⟩
    rintro ⟨p, q, hp, hq, he⟩
    simp only [Interior, Prod.mk.injEq] at hp hq he
    omega
  have hm' : InteriorMinimal ((5 : ℤ), (1 : ℤ)) := by
    refine ⟨by simp [Interior], ?_⟩
    rintro ⟨p, q, hp, hq, he⟩
    simp only [Interior, Prod.mk.injEq] at hp hq he
    omega
  have hne : (S ((4 : ℤ), (1 : ℤ))).Nonempty :=
    ⟨((0 : ℤ), (1 : ℤ)), by simp [S, Dual, Dot]⟩
  have hS : S ((4 : ℤ), (1 : ℤ)) = S ((5 : ℤ), (1 : ℤ)) := by
    ext u
    simp only [S, Dual, Dot, Set.mem_setOf_eq]
    omega
  have := h _ _ hm hm' hne hS
  simp at this
