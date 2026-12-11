import OMAStatements.S_arxiv_2504_16771

open OMA.S_arxiv_2504_16771

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16771.main := by
  intro m S line _
  have h :
      quadricsThrough (Set.range line ∪ S) =
        (LinearMap.ker (restrictToLine S line)).map (quadricsThrough S).subtype := by
    ext q
    rw [Submodule.mem_map]
    constructor
    · intro hq
      change ∀ v ∈ Set.range line ∪ S, q v = 0 at hq
      have hS : q ∈ quadricsThrough S := fun v hv => hq v (Or.inr hv)
      refine ⟨⟨q, hS⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      apply QuadraticMap.ext
      intro x
      change q (line x) = 0
      exact hq _ (Or.inl ⟨x, rfl⟩)
    · rintro ⟨p, hp, rfl⟩
      change ∀ v ∈ Set.range line ∪ S, (p : QuadraticForm ℂ _) v = 0
      intro v hv
      rcases hv with (⟨x, rfl⟩ | hv)
      · have hx := congrArg (fun f : QuadraticForm ℂ (Fin 2 → ℂ) => f x)
          (LinearMap.mem_ker.mp hp)
        exact hx
      · exact p.property v hv
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro hmap p q hpq
    have hz : p - q ∈ LinearMap.ker (restrictToLine S line) := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub (restrictToLine S line) p q, hpq, sub_self]
    have hm := Submodule.mem_map_of_mem (f := (quadricsThrough S).subtype) hz
    rw [hmap, Submodule.mem_bot] at hm
    apply sub_eq_zero.mp
    exact (quadricsThrough S).subtype_injective (hm.trans (map_zero _).symm)
  · intro hinj
    have hker : LinearMap.ker (restrictToLine S line) = ⊥ := by
      apply le_antisymm _ bot_le
      intro p hp
      rw [Submodule.mem_bot]
      exact hinj ((LinearMap.mem_ker.mp hp).trans (map_zero (restrictToLine S line)).symm)
    rw [hker, Submodule.map_bot]
