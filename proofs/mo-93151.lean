import OMAStatements.S_mo_93151
import Mathlib.Topology.DiscreteSubset

open OMA.S_mo_93151

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro X _ _ f hf
  have hclosed : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  refine ⟨hclosed, fun hcompact => hclosed.isCompact, ?_⟩
  intro hcompact hisolated
  exact hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr hisolated)
