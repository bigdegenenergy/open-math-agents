import OMAStatements.S_mo_208147

open OMA.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  simpa only [eq_comm] using (Int.gcd_dvd_iff (a := a) (b := b) (n := n)).symm
