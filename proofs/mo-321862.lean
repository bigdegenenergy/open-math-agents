import OMAStatements.S_mo_321862

open OMA.S_mo_321862

namespace OMA.P_mo_321862

lemma progression_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    a ^ 2 - a + 41 < b ^ 2 - b + 41 := by
  have factor (n : ℕ) : n ^ 2 - n = n * (n - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
  rw [factor a, factor b]
  have hsub : a - 1 < b - 1 := by omega
  have hpos : 0 < a := by omega
  have hmul : a * (a - 1) < a * (b - 1) := mul_lt_mul_of_pos_left hsub hpos
  have hle : a * (b - 1) ≤ b * (b - 1) := by gcongr
  omega

end OMA.P_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> decide +kernel
  · intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exact ((OMA.P_mo_321862.progression_lt ha.1 h).ne heq).elim
    · exact h
    · exact ((OMA.P_mo_321862.progression_lt hb.1 h).ne heq.symm).elim
