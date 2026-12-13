import OMAStatements.S_mo_277743

open OMA.S_mo_277743

theorem OMA.solution : type_of% @OMA.S_mo_277743.main := by
  classical
  intro X cl extensive monotone idempotent exchange B₁ B₂ h₁ s₁ h₂ s₂
  have replace (A : Set X) (x : X) (S : Finset X) :
      x ∈ cl (A ∪ ↑S) → x ∉ cl A →
      ∃ y ∈ S, y ∈ cl (insert x (A ∪ ↑(S.erase y))) := by
    induction S using Finset.induction_on with
    | empty =>
        intro hx hA
        exact (hA (by simpa using hx)).elim
    | insert z S hz ih =>
        intro hx hA
        by_cases ht : x ∈ cl (A ∪ ↑S)
        · obtain ⟨y, hy, hcl⟩ := ih ht hA
          refine ⟨y, Finset.mem_insert_of_mem hy, monotone _ _ ?_ hcl⟩
          apply Set.insert_subset_insert
          apply Set.union_subset_union_right
          intro w hw
          have hw' := Finset.mem_erase.mp hw
          exact Finset.mem_erase.mpr ⟨hw'.1, Finset.mem_insert_of_mem hw'.2⟩
        · have hx' : x ∈ cl (insert z (A ∪ ↑S)) := by
            simpa only [Finset.coe_insert, Set.union_insert] using hx
          refine ⟨z, Finset.mem_insert_self z S, ?_⟩
          have he : (insert z S).erase z = S := by
            ext w
            simp only [Finset.mem_erase, Finset.mem_insert]
            exact ⟨fun h => h.2.resolve_left h.1,
              fun h => ⟨fun e => hz (e ▸ h), Or.inr h⟩⟩
          rw [he]
          exact exchange _ _ _ hx' ht
  have bound (I : Finset X) :
      ∀ (A : Set X) (S : Finset X),
        (∀ x ∈ I, x ∉ cl (A ∪ ↑(I.erase x))) →
        (∀ x, x ∈ cl (A ∪ ↑S)) → I.card ≤ S.card := by
    induction I using Finset.induction_on with
    | empty =>
        intro A S hi hs
        simp
    | insert x I hx ih =>
        intro A S hi hs
        have hA : x ∉ cl A := by
          intro h
          exact hi x (Finset.mem_insert_self x I)
            (monotone _ _ Set.subset_union_left h)
        obtain ⟨y, hy, hycl⟩ := replace A x S (hs x) hA
        have hi' : ∀ z ∈ I, z ∉ cl (insert x A ∪ ↑(I.erase z)) := by
          intro z hz h
          apply hi z (Finset.mem_insert_of_mem hz)
          refine monotone _ _ ?_ h
          intro w hw
          rcases hw with hw | hw
          · rcases Set.mem_insert_iff.mp hw with he | hw
            · subst w
              exact Or.inr (Finset.mem_erase.mpr
                ⟨fun e => hx (e.symm ▸ hz), Finset.mem_insert_self x I⟩)
            · exact Or.inl hw
          · have hw' := Finset.mem_erase.mp hw
            exact Or.inr (Finset.mem_erase.mpr ⟨hw'.1, Finset.mem_insert_of_mem hw'.2⟩)
        have hs' : ∀ z, z ∈ cl (insert x A ∪ ↑(S.erase y)) := by
          have hsub : A ∪ (S : Set X) ⊆ cl (insert x (A ∪ ↑(S.erase y))) := by
            intro w hw
            rcases hw with hw | hw
            · exact extensive _ (Or.inr (Or.inl hw))
            · by_cases e : w = y
              · exact e.symm ▸ hycl
              · exact extensive _ (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨e, hw⟩)))
          intro z
          rw [Set.insert_union]
          exact idempotent _ (monotone _ _ hsub (hs z))
        rw [Finset.card_insert_of_notMem hx, ← Finset.card_erase_add_one hy]
        exact Nat.add_le_add_right (ih (insert x A) (S.erase y) hi' hs') 1
  exact le_antisymm
    (bound B₁ ∅ B₂ (by simpa only [Set.empty_union, Finset.coe_erase] using h₁)
      (by simpa only [Set.empty_union] using s₂))
    (bound B₂ ∅ B₁ (by simpa only [Set.empty_union, Finset.coe_erase] using h₂)
      (by simpa only [Set.empty_union] using s₁))
