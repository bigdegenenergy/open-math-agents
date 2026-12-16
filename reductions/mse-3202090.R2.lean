import OMAStatements.S_mse_3202090

namespace OMA.R_mse_3202090_R2

-- Credit: @bigdegenenergy.

/-- Two even exponents cannot give a collision. -/
def H1 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    Even n → Even m → p ^ n - p ≠ q ^ m - q

/-- The open remainder: classify collisions with at least one odd exponent. -/
def H2 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    (Odd n ∨ Odd m) → p ^ n - p = q ^ m - q → p = 13 ∧ n = 3 ∧ q = 3 ∧ m = 7

/-- A positive gap between two squares is at least the larger square root. -/
lemma square_gap {x y : ℕ} (h : y < x) : y ^ 2 + x ≤ x ^ 2 := by
  have h₁ := Nat.mul_le_mul_right x (show y + 1 ≤ x by omega)
  have h₂ := Nat.mul_le_mul_left y h.le
  nlinarith

lemma even_even : H1 := by
  intro p q n m hp hq _ _ hpq hn hm hnEven hmEven heq
  obtain ⟨a, ha⟩ := hnEven
  obtain ⟨b, hb⟩ := hmEven
  have ha₁ : 1 ≤ a := by omega
  have hb₁ : 1 ≤ b := by omega
  have hp₁ : p ≤ p ^ a := by
    simpa only [pow_one] using pow_le_pow_right₀ hp.one_lt.le ha₁
  have hq₁ : q ≤ q ^ b := by
    simpa only [pow_one] using pow_le_pow_right₀ hq.one_lt.le hb₁
  rw [ha, hb, pow_add, pow_add, ← pow_two, ← pow_two] at heq
  have hp₂ : p ≤ (p ^ a) ^ 2 := hp₁.trans (by
    simpa only [pow_one] using
      pow_le_pow_right₀ (hp.one_lt.le.trans hp₁) (show 1 ≤ (2 : ℕ) by decide))
  have hq₂ : q ≤ (q ^ b) ^ 2 := hq₁.trans (by
    simpa only [pow_one] using
      pow_le_pow_right₀ (hq.one_lt.le.trans hq₁) (show 1 ≤ (2 : ℕ) by decide))
  have hadd : (p ^ a) ^ 2 + q = (q ^ b) ^ 2 + p := by
    calc
      (p ^ a) ^ 2 + q = ((p ^ a) ^ 2 - p + p) + q := by rw [Nat.sub_add_cancel hp₂]
      _ = ((q ^ b) ^ 2 - q + q) + p := by rw [heq]; ac_rfl
      _ = (q ^ b) ^ 2 + p := by rw [Nat.sub_add_cancel hq₂]
  have hs : (q ^ b) ^ 2 < (p ^ a) ^ 2 := by omega
  have hxy : q ^ b < p ^ a := by
    by_contra! h
    exact (not_le_of_gt hs) (Nat.pow_le_pow_left h 2)
  have hg : (q ^ b) ^ 2 + p ^ a ≤ (p ^ a) ^ 2 := square_gap hxy
  have hqpos : 0 < q := hq.pos
  omega

/-- If both exponents are even, H1 rules out equality. Otherwise H2 applies. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_3202090.main := by
  intro h1 h2 p q n m hp hq hop hoq hpq hn hm heq
  rcases Nat.even_or_odd n with hne | hno
  · rcases Nat.even_or_odd m with hme | hmo
    · exact (h1 p q n m hp hq hop hoq hpq hn hm hne hme heq).elim
    · exact h2 p q n m hp hq hop hoq hpq hn hm (Or.inr hmo) heq
  · exact h2 p q n m hp hq hop hoq hpq hn hm (Or.inl hno) heq

end OMA.R_mse_3202090_R2
