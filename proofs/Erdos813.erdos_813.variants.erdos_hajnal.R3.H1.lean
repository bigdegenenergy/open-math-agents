import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R3

/-!
# The quadratic bound in the absence of an independent triple

Credit: @bigdegenenergy
-/

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R3.H1 := by
  classical
  intro n G h₃
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  let D (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)
  have mem_D {v x : Fin n} : x ∈ D v ↔ x ≠ v ∧ ¬ G.Adj v x := by
    simp [D]
  -- Two nonadjacent vertices in D v would form an independent triple with v.
  have clique_D (v : Fin n) : G.IsClique (D v : Set (Fin n)) := by
    intro x hx y hy hxy
    have hx' := mem_D.mp (show x ∈ D v from hx)
    have hy' := mem_D.mp (show y ∈ D v from hy)
    by_contra hn
    apply h₃
    refine ⟨{v, x, y}, ?_⟩
    rw [← SimpleGraph.isNClique_compl, SimpleGraph.is3Clique_triple_iff]
    exact ⟨⟨hx'.1.symm, hx'.2⟩, ⟨hy'.1.symm, hy'.2⟩, ⟨hxy, hn⟩⟩
  -- Maximality ensures that every vertex outside C lies in some D v for v ∈ C.
  have cover : (Finset.univ : Finset (Fin n)) ⊆ C ∪ C.biUnion D := by
    intro x _
    by_cases hx : x ∈ C
    · exact Finset.mem_union_left _ hx
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      by_contra hn
      have hall : ∀ v ∈ C, G.Adj x v := by
        intro v hv
        by_contra hnv
        exact hn ⟨v, hv, mem_D.mpr ⟨fun e => hx (e ▸ hv), fun h => hnv h.symm⟩⟩
      have hi : G.IsClique ((insert x C : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        exact ⟨hC.isClique, fun v hv _ => hall v hv⟩
      have hb := hi.card_le_cliqueNum
      rw [Finset.card_insert_of_notMem hx, hC.card_eq] at hb
      omega
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (C ∪ C.biUnion D).card := Finset.card_le_card cover
    _ ≤ C.card + (C.biUnion D).card := Finset.card_union_le _ _
    _ ≤ C.card + C.card * G.cliqueNum :=
      Nat.add_le_add_left (Finset.card_biUnion_le_card_mul C D _
        (fun v _ => (clique_D v).card_le_cliqueNum)) _
    _ = G.cliqueNum * (G.cliqueNum + 1) := by rw [hC.card_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
