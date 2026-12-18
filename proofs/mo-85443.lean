import OMAStatements.S_mo_85443

open OMA.S_mo_85443

theorem OMA.solution : type_of% @OMA.S_mo_85443.main := by
  intro c
  constructor
  · intro h
    have h23 := h 2 3 (by decide)
    have h13 := h 1 3 (by decide)
    have h12 := h 1 2 (by decide)
    have h03 := h 0 3 (by decide)
    simp (disch := decide) only [Fin.sum_univ_four, if_pos, if_neg, zero_add, add_zero]
      at h23 h13 h12 h03
    have h1 : c 1 = c 0 := add_right_cancel (h03.trans h13.symm)
    have h2 : c 2 = c 0 := (add_left_cancel (h13.trans h23.symm)).trans h1
    have h3 : c 3 = c 0 := (add_left_cancel (h12.trans h23.symm)).trans h1
    intro f
    fin_cases f <;> first | rfl | exact h1 | exact h2 | exact h3
  · intro hc i j hij
    have hzero : c 0 + c 0 = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | simp (disch := decide) only
          [Fin.sum_univ_four, if_pos, if_neg, zero_add, add_zero, hc, hzero]
