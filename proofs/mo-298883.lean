import OMAStatements.S_mo_298883
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_298883

theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  constructor
  · intro A _ x d h
    refine ⟨?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        calc
          d * x ^ (n.succ + 1) - x ^ (n.succ + 1) * d =
              (d * x ^ (n + 1) - x ^ (n + 1) * d) * x +
                x ^ (n + 1) * (d * x - x * d) := by
                  rw [pow_succ x n.succ]
                  noncomm_ring
          _ = ((n.succ + 1 : ℕ) : A) * x ^ n.succ := by
            rw [ih, h, mul_one, mul_assoc, ← pow_succ]
            simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · change x * (-d) - (-d) * x = 1
      simpa only [mul_neg, neg_mul, neg_sub_neg] using h
    · change (-(-x), -(-d)) = (x, d)
      simp
  · intro R _
    apply LinearMap.ext
    intro p
    change Polynomial.derivative (Polynomial.X * p) -
      Polynomial.X * Polynomial.derivative p = p
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]
