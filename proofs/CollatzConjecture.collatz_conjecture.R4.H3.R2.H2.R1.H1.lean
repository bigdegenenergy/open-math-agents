import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1
import Mathlib

/-! Explicit predecessor for `CollatzConjecture.collatz_conjecture.R4.H3.R2.H2.R1.H1`.

For `b = 432 * q + 5`, `(8 * b - 1) / 3 = 1152 * q + 13`, which is odd. Its orbit is
`1152 q + 13 ↦ 3456 q + 40 ↦ 1728 q + 20 ↦ 864 q + 10 ↦ 432 q + 5`. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1.H1 := by
  intro b hb
  obtain ⟨q, rfl⟩ : ∃ q, b = 432 * q + 5 := ⟨b / 432, by omega⟩
  have hm : (8 * (432 * q + 5) - 1) / 3 = 2 * (576 * q + 6) + 1 := by omega
  rw [hm]
  refine ⟨by omega, odd_two_mul_add_one _, ?_⟩
  have s1 : CollatzConjecture.collatzStep (2 * (576 * q + 6) + 1) = 2 * (1728 * q + 20) := by
    unfold CollatzConjecture.collatzStep
    rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one _)]
    ring
  have s2 : CollatzConjecture.collatzStep (2 * (1728 * q + 20)) = 2 * (864 * q + 10) := by
    unfold CollatzConjecture.collatzStep
    rw [if_pos (even_two_mul _)]
    omega
  have s3 : CollatzConjecture.collatzStep (2 * (864 * q + 10)) = 2 * (432 * q + 5) := by
    unfold CollatzConjecture.collatzStep
    rw [if_pos (even_two_mul _)]
    omega
  have s4 : CollatzConjecture.collatzStep (2 * (432 * q + 5)) = 432 * q + 5 := by
    unfold CollatzConjecture.collatzStep
    rw [if_pos (even_two_mul _)]
    omega
  show CollatzConjecture.collatzStep^[0 + 1 + 1 + 1 + 1] (2 * (576 * q + 6) + 1) = 432 * q + 5
  rw [Function.iterate_succ_apply, s1, Function.iterate_succ_apply, s2,
    Function.iterate_succ_apply, s3, Function.iterate_succ_apply, s4,
    Function.iterate_zero_apply]
