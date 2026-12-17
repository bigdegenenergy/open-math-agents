import OMAReductions.R_mo_273933_R1

-- Finite verification credited to @bigdegenenergy.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_273933_R1.H1 := by
  intro n hn hbound hne
  interval_cases n <;> first | contradiction | decide +kernel
