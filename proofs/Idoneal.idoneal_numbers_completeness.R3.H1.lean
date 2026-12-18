import OMAReductions.R_Idoneal_idoneal_numbers_completeness_R3

/-! The small-divisor case of idoneal-number completeness. -/

-- Credit: @bigdegenenergy
open Idoneal (IsIdoneal knownIdonealNumbers)

/-- A divisor `d ≥ 3` of `n + 1` cannot be smaller than its complementary
factor when `n` is idoneal: the two factors minus one, together with `1`,
would give a forbidden triple. -/
private theorem bound_of_dvd {n d : ℕ} (hd : 3 ≤ d) (hdiv : d ∣ n + 1)
    (hi : IsIdoneal n) : n + 1 ≤ d * d := by
  obtain ⟨q, hq⟩ := hdiv
  by_contra! hlarge
  have hdq : d < q := by
    by_contra! hle
    have hmul : d * q ≤ d * d := Nat.mul_le_mul_left d hle
    omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  apply hi.2
  refine ⟨1, a, b, by decide, by omega, by omega, ?_⟩
  change n + 1 = (a + 1) * (b + 1) at hq
  have heq : (a + 1) * (b + 1) = (1 * a + a * b + 1 * b) + 1 := by ring
  exact Nat.add_right_cancel (hq.trans heq)

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Idoneal_idoneal_numbers_completeness_R3.H1 := by
  intro n hdiv hi
  rcases hdiv with h | h | h
  · have hb := bound_of_dvd (by decide : 3 ≤ 3) h hi
    obtain ⟨q, hq⟩ := h
    have hn : n = 2 ∨ n = 5 ∨ n = 8 := by omega
    rcases hn with rfl | rfl | rfl <;> decide
  · have hb := bound_of_dvd (by decide : 3 ≤ 4) h hi
    obtain ⟨q, hq⟩ := h
    have hn : n = 3 ∨ n = 7 ∨ n = 11 ∨ n = 15 := by omega
    rcases hn with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact (hi.2 ⟨1, 2, 3, by decide, by decide, by decide, by decide⟩).elim
    · decide
  · have hb := bound_of_dvd (by decide : 3 ≤ 5) h hi
    obtain ⟨q, hq⟩ := h
    have hn : n = 4 ∨ n = 9 ∨ n = 14 ∨ n = 19 ∨ n = 24 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact (hi.2 ⟨1, 2, 4, by decide, by decide, by decide, by decide⟩).elim
    · exact (hi.2 ⟨1, 3, 4, by decide, by decide, by decide, by decide⟩).elim
    · decide
