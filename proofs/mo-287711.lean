import OMAStatements.S_mo_287711

-- Credit: @bigdegenenergy

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_287711.main := by
  intro X _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ s
    exact ⟨IsSeqClosed.isClosed, IsClosed.isSeqClosed⟩
  · intro _ s a
    exact mem_closure_iff_seq_limit
  · intro _ s h
    exact h.isClosed
  · intro _ s a h
    exact mem_closure_iff_seq_limit.mp h
