import OMAStatements.S_mo_244271
import Mathlib.Topology.Algebra.Module.Basic

open OMA.S_mo_244271

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have hInterior : interior (E : Set B) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun h => hE (E.eq_top_of_nonempty_interior' h)
  refine ⟨hInterior, fun hClosed => ?_⟩
  simpa only [IsNowhereDense, hClosed.closure_eq] using hInterior
