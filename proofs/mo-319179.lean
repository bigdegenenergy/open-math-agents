import OMAStatements.S_mo_319179

open OMA.S_mo_319179

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R total A hA
  let witness (x x' : X) : X := Classical.choose (total x x')
  let stage : ℕ → Set X := Nat.rec A fun _ S => S ∪ Set.image2 witness S S
  have hcount : ∀ n, (stage n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union (ih.image2 ih witness)
  have hmono : Monotone stage := monotone_nat_of_le_succ fun n =>
    show stage n ⊆ stage n ∪ Set.image2 witness (stage n) (stage n) from
      Set.subset_union_left
  refine ⟨⋃ n, stage n, Set.countable_iUnion hcount, Set.subset_iUnion stage 0, ?_⟩
  intro x hx x' hx'
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx'
  let k := max n m
  have hxk : x ∈ stage k := hmono (le_max_left n m) hn
  have hx'k : x' ∈ stage k := hmono (le_max_right n m) hm
  refine ⟨witness x x', Set.mem_iUnion_of_mem (k + 1) ?_, Classical.choose_spec (total x x')⟩
  exact Set.mem_union_right (stage k) (Set.mem_image2_of_mem hxk hx'k)
