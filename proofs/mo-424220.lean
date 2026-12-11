import OMAStatements.S_mo_424220

open OMA.S_mo_424220

theorem OMA.solution : type_of% @OMA.S_mo_424220.main := by
  intro X h B hB
  exact (not_le_of_gt (rank_lt_rank_dual h)) (B.rank_le_of_surjective hB)
