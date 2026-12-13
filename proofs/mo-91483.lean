import OMAStatements.S_mo_91483
import Mathlib.Data.Fintype.Perm

open OMA.S_mo_91483

namespace OMA.P_mo_91483

def forwardEdge (a b : Fin 6) : Bool :=
  match a.val, b.val with
  | 0, 1 | 0, 2 | 1, 2 | 1, 3 | 2, 4 | 4, 5 => true
  | _, _ => false

def edge (a b : Fin 6) : Bool :=
  forwardEdge a b || forwardEdge b a

def graph : SimpleGraph (Fin 6) where
  Adj a b := edge a b = true
  symm := ⟨fun a b h => by simpa only [edge, Bool.or_comm] using h⟩
  loopless := ⟨by
    change ∀ a : Fin 6, edge a a ≠ true
    decide⟩

def preservesEdges (p : Equiv.Perm (Fin 6)) : Bool :=
  edge (p 0) (p 1) && edge (p 0) (p 2) && edge (p 1) (p 2) &&
    edge (p 1) (p 3) && edge (p 2) (p 4) && edge (p 4) (p 5)

set_option maxHeartbeats 4000000 in
theorem checked :
    ((permsOfList (List.finRange 6)).all fun p =>
      !preservesEdges p || (List.finRange 6).all (fun a => decide (p a = a))) = true := by
  decide +kernel

theorem rigid (p : Equiv.Perm (Fin 6)) (hp : preservesEdges p = true) (a : Fin 6) :
    p a = a := by
  have hm : p ∈ permsOfList (List.finRange 6) :=
    mem_permsOfList_of_mem fun x _ => List.mem_finRange x
  have h := List.all_eq_true.mp checked p hm
  simp only [hp, Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange a))

end OMA.P_mo_91483

open OMA.P_mo_91483

theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  refine ⟨graph, ?_⟩
  intro φ
  apply RelIso.ext
  intro a
  apply rigid φ.toEquiv _ a
  simp only [preservesEdges, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨φ.map_adj_iff.mpr (show graph.Adj 0 1 from rfl),
    φ.map_adj_iff.mpr (show graph.Adj 0 2 from rfl)⟩,
    φ.map_adj_iff.mpr (show graph.Adj 1 2 from rfl)⟩,
    φ.map_adj_iff.mpr (show graph.Adj 1 3 from rfl)⟩,
    φ.map_adj_iff.mpr (show graph.Adj 2 4 from rfl)⟩,
    φ.map_adj_iff.mpr (show graph.Adj 4 5 from rfl)⟩
