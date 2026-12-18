import OMAStatements.S_mo_223803

open OMA.S_mo_223803

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals
    simp only [MirRel, mir]
    simp only [
      show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} by decide,
      show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide,
      show Finset.Icc 1 (11 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide,
      show Finset.Icc 1 (13 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, map_pow,
      Polynomial.C_eq_natCast]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one]
    reduce_mod_char
    ring_nf
    reduce_mod_char
