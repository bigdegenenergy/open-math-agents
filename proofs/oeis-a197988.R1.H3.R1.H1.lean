import OMAReductions.R_oeis_a197988_R1_H3_R1
import Mathlib

/-!
`Equiv.Perm (Fin 3)` is finite, so the statement is a finite check: each of the two elements
with `g * g ≠ 1` is a conjugate of `rot`.
-/

theorem OMA.solution : OMA.R_oeis_a197988_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a197988_R1_H3_R1.H1
  decide
