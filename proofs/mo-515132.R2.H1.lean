import OMAReductions.R_mo_515132_R2

-- Credit: @bigdegenenergy

open OMA.S_mo_515132
open scoped BigOperators

private theorem axis_base : axisPrimeSum 0 = 0 := by
  simp [axisPrimeSum]

private theorem diagonal_base : diagonalPrimeProduct 0 = 1 := by
  simp [diagonalPrimeProduct]

private theorem axis_next (n : ℕ) (hn : 1 ≤ n) :
    axisPrimeSum n = ((axisEntries n).filter Nat.Prime).sum id + axisPrimeSum (n - 1) := by
  unfold axisPrimeSum
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc hn, Finset.sum_insert]
  simp only [Finset.mem_Icc]
  omega

private theorem diagonal_next (n : ℕ) (hn : 1 ≤ n) :
    diagonalPrimeProduct n =
      ((diagonalEntries n).filter Nat.Prime).prod id * diagonalPrimeProduct (n - 1) := by
  unfold diagonalPrimeProduct
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc hn, Finset.prod_insert]
  simp only [Finset.mem_Icc]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_mo_515132_R2.H1 := by
  intro n hn h30
  interval_cases n <;>
    simp (disch := decide) only [axis_base, diagonal_base, axis_next, diagonal_next,
      Nat.reduceSub] <;>
    norm_num [axisEntries, diagonalEntries, Finset.filter_insert, Finset.filter_singleton,
      Finset.sum_insert, Finset.prod_insert, Finset.mem_insert]
