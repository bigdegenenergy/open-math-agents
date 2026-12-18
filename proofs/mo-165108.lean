import OMAStatements.S_mo_165108

open OMA.S_mo_165108

namespace OMA.P_mo_165108

theorem cubic_norm (w a b c : ℂ) (h3 : w ^ 3 = 1) (hs : w + w ^ 2 = -1) :
    (a + b + c) * (a + w * b + w ^ 2 * c) * (a + w ^ 2 * b + w * c) =
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
  have h4 : w ^ 4 = w := by rw [show 4 = 3 + 1 by decide, pow_succ, h3, one_mul]
  have hpair :
      (a + w * b + w ^ 2 * c) * (a + w ^ 2 * b + w * c) =
        a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c := by
    linear_combination (a * (b + c) + b * c) * hs +
      (b ^ 2 + c ^ 2) * h3 + b * c * h4
  rw [mul_assoc, hpair]
  ring

end OMA.P_mo_165108

open OMA.P_mo_165108

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  symm
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hw : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have h3 : w ^ 3 = 1 := hw.pow_eq_one
  have hs : w + w ^ 2 = -1 := by
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (hw.ne_one (by decide))
    have hzero : (w - 1) * (w + w ^ 2 + 1) = 0 := by
      linear_combination h3
    have hsum := (mul_eq_zero.mp hzero).resolve_left hne
    linear_combination hsum
  have inner (t : ℂ) : (∏ j : Fin 3, (t + w ^ (j : ℕ) * z)) = t ^ 3 + z ^ 3 := by
    rw [Fin.prod_univ_three]
    change (t + w ^ 0 * z) * (t + w ^ 1 * z) * (t + w ^ 2 * z) = _
    simpa using cubic_norm w t z 0 h3 hs
  change (∏ i : Fin 3, ∏ j : Fin 3, (x + w ^ (i : ℕ) * y + w ^ (j : ℕ) * z)) = _
  simp only [inner, Fin.prod_univ_three]
  change ((x + w ^ 0 * y) ^ 3 + z ^ 3) * ((x + w ^ 1 * y) ^ 3 + z ^ 3) *
    ((x + w ^ 2 * y) ^ 3 + z ^ 3) = _
  simp only [pow_zero, pow_one, one_mul]
  let a := x ^ 3 + y ^ 3 + z ^ 3
  let b := 3 * x ^ 2 * y
  let c := 3 * x * y ^ 2
  have h4 : w ^ 4 = w := by rw [show 4 = 3 + 1 by decide, pow_succ, h3, one_mul]
  have h6 : w ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, h3, one_pow]
  have e0 : (x + y) ^ 3 + z ^ 3 = a + b + c := by
    dsimp [a, b, c]
    ring
  have e1 : (x + w * y) ^ 3 + z ^ 3 = a + w * b + w ^ 2 * c := by
    dsimp [a, b, c]
    linear_combination y ^ 3 * h3
  have e2 : (x + w ^ 2 * y) ^ 3 + z ^ 3 = a + w ^ 2 * b + w * c := by
    dsimp [a, b, c]
    linear_combination y ^ 3 * h6 + (3 * x * y ^ 2) * h4
  rw [e0, e1, e2, cubic_norm w a b c h3 hs]
  dsimp [a, b, c, F]
  ring
