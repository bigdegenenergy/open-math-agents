import OMAReductions.R_mo_58128_R2

-- Credit: @bigdegenenergy for the low-density reduction and edge count.
theorem OMA.solution : OMA.R_mo_58128_R2.H1 := by
  intro n G inst hcover hdensity
  let pairs (s : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    s.offDiag.image Sym2.mk.uncurry
  have hsubset : G.edgeFinset ⊆ (G.cliqueFinset 4).biUnion pairs := by
    intro e
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro he
      have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      obtain ⟨s, hs, hu, hv⟩ := hcover u v hadj
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, hadj.ne⟩, rfl⟩⟩
  have hpairs (s : Finset (Fin n)) (hs : s ∈ G.cliqueFinset 4) : (pairs s).card = 6 := by
    dsimp [pairs]
    rw [Sym2.card_image_offDiag, (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq]
    decide
  have hcount : G.edgeFinset.card ≤ 6 * (G.cliqueFinset 4).card := calc
    _ ≤ ((G.cliqueFinset 4).biUnion pairs).card := Finset.card_le_card hsubset
    _ ≤ ∑ s ∈ G.cliqueFinset 4, (pairs s).card := Finset.card_biUnion_le
    _ = ∑ _s ∈ G.cliqueFinset 4, (6 : ℕ) := Finset.sum_congr rfl hpairs
    _ = _ := by simp [Nat.mul_comm]
  have hcountR : (G.edgeFinset.card : ℝ) ≤ 6 * (G.cliqueFinset 4).card := by
    exact_mod_cast hcount
  have hdensityR : 40 * (G.edgeFinset.card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
    exact_mod_cast hdensity
  linarith only [hcountR, hdensityR]
