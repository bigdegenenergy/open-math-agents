import OMAStatements.S_mo_467481

open OMA.S_mo_467481

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467481.main) := by
  classical
  intro h
  obtain ⟨f, _, hf⟩ := h
  let G : SimpleGraph (Fin 1) := ⊥
  have noEdge (u v : Fin 1) (h : G.Adj u v) : False :=
    (SimpleGraph.bot_adj u v).mp h
  let D : PlaneDrawing G :=
    { pos := fun _ => (0, 0)
      pos_inj := fun _ _ _ => Subsingleton.elim _ _
      arc := fun u v h => (noEdge u v h).elim
      arc_cont := fun u v h => (noEdge u v h).elim
      arc_inj := fun u v h => (noEdge u v h).elim
      arc_start := fun u v h => (noEdge u v h).elim
      arc_end := fun u v h => (noEdge u v h).elim
      arc_symm := fun u v h => (noEdge u v h).elim
      arc_avoid := fun u v h => (noEdge u v h).elim }
  obtain ⟨S, _, _, hs⟩ := hf 1 G D
  have hm := hs (0 : Fin 1)
  have hp : (0 : Fin 1) ∈ Finset.univ.filter
      (fun v => (removeIntersecting D S).Reachable 0 v) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
  have hc := Finset.card_pos.mpr ⟨_, hp⟩
  omega
