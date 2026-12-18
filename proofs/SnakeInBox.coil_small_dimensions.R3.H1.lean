import OMAReductions.R_SnakeInBox_coil_small_dimensions_R3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.Powerset

/-! The maximum induced cycle length in the three-dimensional cube. -/

-- Credit: @bigdegenenergy.

open SnakeInBox SimpleGraph symmDiff

private abbrev Vertex := Finset (Fin 3)
private abbrev Cube := Hypercube 3

private instance : DecidableRel Cube.Adj := by
  unfold Cube Hypercube
  infer_instance

-- Among the subsets with at least seven vertices, none has all degrees at most two.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem large_subset : ∀ t : Finset Vertex, 6 < t.card →
    ∃ v : Vertex, v ∈ t ∧ 2 < (t.filter (Cube.Adj v)).card := by
  decide

private theorem cycle_bound {u : Vertex} (p : Cube.Walk u u)
    (hc : p.IsCycle) (hi : p.toSubgraph.IsInduced) : p.length ≤ 6 := by
  let t := p.support.tail.toFinset
  have ht : t.card = p.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
    simp
  have hmem (v : Vertex) : v ∈ t ↔ v ∈ p.support := by
    change v ∈ p.support.tail.toFinset ↔ _
    rw [List.mem_toFinset, p.mem_support_iff]
    constructor
    · exact Or.inr
    · rintro (rfl | hv)
      · exact p.end_mem_tail_support hc.not_nil
      · exact hv
  by_contra! h
  obtain ⟨v, hv, hd⟩ := large_subset t (ht.symm ▸ h)
  have he : (↑(t.filter (Cube.Adj v)) : Set Vertex) = p.toSubgraph.neighborSet v := by
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, hmem, Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨hw, ha⟩
      exact hi (p.mem_verts_toSubgraph.mpr ((hmem v).mp hv)) (p.mem_verts_toSubgraph.mpr hw) ha
    · intro ha
      exact ⟨Walk.mem_support_of_adj_toSubgraph ha.symm, p.toSubgraph.adj_sub ha⟩
  rw [← Set.ncard_coe_finset, he, hc.ncard_neighborSet_toSubgraph_eq_two ((hmem v).mp hv)] at hd
  exact (lt_irrefl _ hd)

-- The six vertices other than ∅ and {0,1,2}, in cyclic order.
private def a : Vertex := {0}
private def ab : Vertex := {0, 1}
private def c : Vertex := {1}
private def d : Vertex := {1, 2}
private def e : Vertex := {2}
private def f : Vertex := {2, 0}

private def hexagon : Cube.Walk a a :=
  .cons (show Cube.Adj a ab by decide) <|
  .cons (show Cube.Adj ab c by decide) <|
  .cons (show Cube.Adj c d by decide) <|
  .cons (show Cube.Adj d e by decide) <|
  .cons (show Cube.Adj e f by decide) <|
  .cons (show Cube.Adj f a by decide) .nil

private theorem hexagon_cycle : hexagon.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  change ([ab, c, d, e, f, a] : List Vertex).Nodup ∧ 3 ≤ 6
  decide

private theorem hexagon_induced : hexagon.toSubgraph.IsInduced := by
  rw [Walk.isInduced_toSubgraph, Walk.isChordless_iff_forall_mem_edges]
  have h : ∀ u v : Vertex, u ∈ hexagon.support → v ∈ hexagon.support →
      Cube.Adj u v → s(u, v) ∈ hexagon.edges := by decide
  intro u v
  exact h u v

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R3.H1 := by
  change sSup {k | ∃ S : Subgraph Cube, IsCoilInGraphOfLength Cube S k} = 6
  let L : Set ℕ := {k | ∃ S : Subgraph Cube, IsCoilInGraphOfLength Cube S k}
  change sSup L = 6
  have hle : ∀ k ∈ L, k ≤ 6 := by
    rintro k ⟨S, hi, u, p, hc, rfl, rfl⟩
    exact cycle_bound p hc hi
  have h6 : 6 ∈ L := ⟨_, hexagon_induced, _, hexagon, hexagon_cycle, rfl, rfl⟩
  exact le_antisymm (csSup_le ⟨6, h6⟩ hle) (le_csSup ⟨6, hle⟩ h6)
