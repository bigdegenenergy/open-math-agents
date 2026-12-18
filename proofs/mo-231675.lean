import OMAStatements.S_mo_231675

open OMA.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  constructor
  · intro x
    have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀' hdReal]
    exact_mod_cast (Iff.rfl : x ≤ d * t ↔ x ≤ d * t)
  · rw [Nat.card_Icc, Nat.sub_zero]
