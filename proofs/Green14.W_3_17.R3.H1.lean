import OMAReductions.R_Green14_W_3_17_R3

-- Credit: @bigdegenenergy for the bit certificate.

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3.H1 := by
  unfold OMA.R_Green14_W_3_17_R3.H1
  decide
