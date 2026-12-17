import OMAReductions.R_mo_232009_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_232009 (HasCliqueMinor)

private lemma singletonBranchSets {V : Type} {G : SimpleGraph V} {n : ℕ}
    (f : Fin n → V) (hf : Function.Injective f)
    (hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : HasCliqueMinor G n := by
  refine ⟨fun i => {f i}, ?_, ?_, ?_⟩
  · intro i j hij
    simpa only [Set.disjoint_singleton_left, Set.mem_singleton_iff] using
      (fun h : f i = f j => hij (hf h))
  · intro i
    haveI : Nonempty ↥({f i} : Set V) := ⟨⟨f i, Set.mem_singleton _⟩⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro i j hij
    exact ⟨f i, Set.mem_singleton _, f j, Set.mem_singleton _, hadj i j hij⟩

theorem OMA.solution : OMA.R_mo_232009_R2.H1 := by
  intro V _ G t heq hminor
  have hbound : G.cliqueNum ≤ t := by
    by_contra! h
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    let e := (Finset.equivFinOfCardEq hs.card_eq).symm
    let f : Fin (t + 1) → V := fun i => (e (Fin.castLEEmb (Nat.succ_le_of_lt h) i)).val
    have hf : Function.Injective f :=
      Subtype.val_injective.comp (e.injective.comp (Fin.castLEEmb (Nat.succ_le_of_lt h)).injective)
    apply hminor (singletonBranchSets f hf ?_)
    intro i j hij
    exact hs.isClique (e (Fin.castLEEmb (Nat.succ_le_of_lt h) i)).property
      (e (Fin.castLEEmb (Nat.succ_le_of_lt h) j)).property (fun h' => hij (hf h'))
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  rw [heq]
  exact_mod_cast hbound
