import OMAReductions.R_mo_378950_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_378950 (HasCompleteMinor hadwiger)

private lemma branch_bound {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasCompleteMinor G k) : k ≤ n := by
  classical
  obtain ⟨bags, hc, hd⟩ := h
  have hrep : ∀ i, ∃ v : Fin n, v ∈ bags i := by
    intro i
    obtain ⟨v⟩ := (hc i).nonempty
    exact ⟨v.val, v.property⟩
  choose f hf using hrep
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hd i j hne).1 (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f hinj

private lemma vertex_bound (n : ℕ) (G : SimpleGraph (Fin n)) : hadwiger G ≤ n := by
  unfold hadwiger
  apply csSup_le
  · refine ⟨0, ?_⟩
    change HasCompleteMinor G 0
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro k hk
    exact branch_bound hk

private lemma complete_minor (n : ℕ) : HasCompleteMinor (⊤ : SimpleGraph (Fin n)) n := by
  refine ⟨fun i => {i}, ?_, ?_⟩
  · intro i
    haveI : Nonempty (↑(({i} : Finset (Fin n)) : Set (Fin n))) := ⟨⟨i, by simp⟩⟩
    haveI : Subsingleton (↑(({i} : Finset (Fin n)) : Set (Fin n))) := by
      constructor
      intro x y
      apply Subtype.ext
      have hx : x.val = i := by simpa using x.property
      have hy : y.val = i := by simpa using y.property
      exact hx.trans hy.symm
    exact SimpleGraph.Connected.of_subsingleton
  · intro i j hij
    refine ⟨?_, i, Finset.mem_singleton_self i, j, Finset.mem_singleton_self j, ?_⟩
    · simpa [Finset.disjoint_singleton_left] using hij
    · exact hij

theorem OMA.solution : OMA.R_mo_378950_R1.H1 := by
  refine ⟨vertex_bound, ?_⟩
  intro n
  apply le_antisymm (vertex_bound n ⊤)
  unfold hadwiger
  exact le_csSup ⟨n, fun _ hk => branch_bound hk⟩ (complete_minor n)
