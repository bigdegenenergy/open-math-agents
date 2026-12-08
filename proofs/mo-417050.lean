import OMAStatements.S_mo_417050

open OMA.S_mo_417050

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  classical
  intro V T hV
  have hd := T.dist_circumcenter_eq_circumradius'
  have hred (i : Fin 3) :
      T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i) ↔
        ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter := by
    simp only [reducedCell, Set.mem_iInter, halfSpace, Set.mem_setOf_eq,
      Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range, hd i]
    constructor
    · intro h m hm hn
      rw [dist_comm m T.circumcenter]
      exact h m ⟨hm, hn⟩
    · intro h m hm
      rw [dist_comm T.circumcenter m]
      exact h m hm.1 hm.2
  have hfull (i : Fin 3) :
      T.circumcenter ∈ voronoiCell V (T.points i) ↔
        ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter := by
    simp only [voronoiCell, Set.mem_iInter, halfSpace, Set.mem_setOf_eq,
      Finset.mem_erase, hd i]
    constructor
    · intro h m hm hn
      rw [dist_comm m T.circumcenter]
      apply h m
      refine ⟨?_, hm⟩
      intro he
      exact hn ⟨i, he.symm⟩
    · intro h m hm
      by_cases hr : m ∈ Set.range T.points
      · obtain ⟨j, rfl⟩ := hr
        rw [hd j]
      · rw [dist_comm T.circumcenter m]
        exact h m hm.2 hr
  have heq (i : Fin 3) := (hfull i).trans (hred i).symm
  refine ⟨heq, ?_, ?_, hred⟩
  · exact and_congr (heq 0) (and_congr (heq 1) (heq 2))
  · intro i j
    exact (hred i).trans (hred j).symm
