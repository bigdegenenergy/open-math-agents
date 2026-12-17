import OMAStatements.S_mo_277510

open OMA.S_mo_277510

theorem OMA.solution : type_of% @OMA.S_mo_277510.main := by
  intro V _ _ _ mu s
  constructor
  · intro x y hconvex hminX hminY hx hy
    exact hconvex.eq_of_isMinOn hminX hminY hx hy
  · intro hcompact hnonempty hcontinuous
    exact hcompact.exists_isMinOn hnonempty hcontinuous
