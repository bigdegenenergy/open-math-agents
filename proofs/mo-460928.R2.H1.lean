import OMAReductions.R_mo_460928_R2

-- Credit: @bigdegenenergy

private theorem equalPairsOfEqualSums (a b c d : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b = c + d) (hp : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hz : a + b = 0
  · left
    constructor <;> omega
  have hspos : 0 < a + b := by omega
  have hbound : a * b + c * d < (a + b) ^ 2 := by
    have hab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hcd : 4 * (c * d) ≤ (a + b) ^ 2 := by
      rw [hs]
      nlinarith [sq_nonneg (c - d)]
    linarith [pow_pos hspos 2]
  have hrewrite : ∀ x y : ℤ,
      x ^ 5 + y ^ 5 = (x + y) ^ 5 - 5 * (x + y) ^ 3 * (x * y) +
        5 * (x + y) * (x * y) ^ 2 := by
    intro x y
    ring
  rw [hrewrite a b, hrewrite c d, ← hs] at hp
  have hfactor : 5 * (a + b) * (a * b - c * d) *
      (a * b + c * d - (a + b) ^ 2) = 0 := by
    linear_combination hp
  have hprod : a * b = c * d := by
    rcases mul_eq_zero.mp hfactor with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact (ne_of_gt (mul_pos (by norm_num) hspos) h).elim
      · exact sub_eq_zero.mp h
    · exact (ne_of_lt (sub_neg.mpr hbound) h).elim
  have hroots : (a - c) * (a - d) = 0 := by
    linear_combination a * hs - hprod
  rcases mul_eq_zero.mp hroots with h | h
  · have hac := sub_eq_zero.mp h
    exact Or.inl ⟨hac, by omega⟩
  · have had := sub_eq_zero.mp h
    exact Or.inr ⟨had, by omega⟩

theorem OMA.solution : OMA.R_mo_460928_R2.H1 := by
  intro a b c d hs hp
  have hs' : (a : ℤ) + b = (c : ℤ) + d := by exact_mod_cast hs
  have hp' : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by
    exact_mod_cast hp
  rcases equalPairsOfEqualSums (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ)
      (Int.natCast_nonneg a) (Int.natCast_nonneg b)
      (Int.natCast_nonneg c) (Int.natCast_nonneg d) hs' hp' with h | h
  · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
